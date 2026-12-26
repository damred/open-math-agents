import OMAReductions.R_Erdos128_erdos_128_R4_H2_R6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Sparse halves in balanced paired families of arbitrary rank

This proves the finite triangle-free graph theorem for arbitrary independent outside
types and arbitrary many mutually anticomplete pairs with equal opposing wing sizes.
The outside set has size below two fifths in a counterexample by the merged R4
independence bound. Two explicit fractional half policies therefore suffice, and
two-coordinate rounding produces actual vertices. The theorem does not assert the
general sparse-halves conjecture, nor does the submission assert equality rigidity.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R6_H1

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

namespace ErdosFiniteHostFiber26
open Finset SimpleGraph ErdosKempeFiber26
variable {V τ:Type} [Fintype V] [Fintype τ] [DecidableEq τ]
lemma sum₂ (f:V→τ)(g:τ→τ→ℝ): (∑u,∑v,g (f u) (f v))=
 ∑s,∑t,count f s*(count f t*g s t):=by
 calc
  _=∑u,∑t,count f t*g (f u) t:=sum_congr rfl (fun u _=>sum_fiber f (g (f u)))
  _=∑s,count f s*(∑t,count f t*g s t):=sum_fiber f (fun s=>∑t,count f t*g s t)
  _=_:=by simp_rw[mul_sum]
/-- A host-model half certificate transfers to a genuine half of the source graph. -/
theorem transfer [DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→τ)(h:τ→τ→ Bool)
 (map:∀u v,G.Adj u v → h (f u) (f v)=true)(w:τ→ℝ)(wn:∀s,0≤ w s)(box:∀s,w s≤ count f s)
 (size:(Fintype.card V:ℝ)≤2*∑s,w s)(L:ℝ)(Ln:0≤ L)
 (charge:(∑s,∑t,if h s t then w s*w t else 0)≤2*L):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℝ)≤ L:=by
 classical
 let p(s:τ):ℝ:=w s/count f s
 have cn(s:τ):0≤ count f s:=by unfold count;positivity
 have pn(s:τ):0≤ p s:=div_nonneg (wn s) (cn s)
 have cap(s:τ):p s≤1:=by
  by_cases z:count f s=0
  · simp[p,z]
  · exact (div_le_one₀ (lt_of_le_of_ne (cn s) (Ne.symm z))).mpr (box s)
 have fiber(s:τ):count f s*p s=w s:=by
  by_cases z:count f s=0
  · have wz:w s=0:=le_antisymm (by simpa only[z] using box s) (wn s);simp[z,wz]
  · unfold p;field_simp
 apply ErdosRealRounding.round_to G (fun v=>p (f v)) L Ln (fun v=>⟨pn _,cap _⟩)
 · rw[sum_fiber f p];simp_rw[fiber];linarith only[size]
 · calc
    _≤∑u,∑v,if h (f u) (f v) then p (f u)*p (f v) else 0:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro v _;by_cases e:G.Adj u v
     · simp[e,map u v e]
     · cases h (f u) (f v) <;>simp[e,mul_nonneg (pn _) (pn _)]
    _=∑s,∑t,if h s t then w s*w t else 0:=by
     rw[sum₂ f (fun s t=>if h s t then p s*p t else 0)]
     apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _;cases h s t
     · simp
     · simp only[if_true];rw[←fiber s,←fiber t];ring
    _≤_:=charge
end ErdosFiniteHostFiber26

namespace ErdosPairedFanPolicies26
open Finset
variable {I E : Type} [Fintype E]
noncomputable def load (p:E→ℝ)(bits:E→ I→ Bool)(i:I)(b:Bool):ℝ := ∑e,if bits e i=b then p e else 0
lemma loads (p:E→ℝ)(bits:E→ I→ Bool)(i:I):load p bits i false+load p bits i true=∑e,p e:=by
 classical
 unfold load;rw[←sum_add_distrib];apply sum_congr rfl;intro e _;cases h:bits e i <;>simp
lemma loadN (p:E→ℝ)(pn:∀e,0≤ p e)(bits:E→ I→ Bool)(i:I)(b:Bool):0≤ load p bits i b:=by
 unfold load;exact sum_nonneg (fun e _=>by split <;>simp_all)
lemma cheapBit (p:E→ℝ)(bits:E→ I→ Bool)(i:I): ∃b:Bool,2*load p bits i b≤∑e,p e:=by
 have a:=loads p bits i;rcases le_total (load p bits i false) (load p bits i true) with h|h
 · exact ⟨false,by linarith only[a,h]⟩
 · exact ⟨true,by linarith only[a,h]⟩
lemma largestBit (p:E→ℝ)(bits:E→ I→ Bool)(i:I): ∃b:Bool,(∑e,p e)≤2*load p bits i b:=by
 have a:=loads p bits i;rcases le_total (load p bits i false) (load p bits i true) with h|h
 · exact ⟨true,by linarith only[a,h]⟩
 · exact ⟨false,by linarith only[a,h]⟩
/-- Up to half of all outside vertices can be kept disjoint from one marked wing. -/
lemma selectOutside (p:E→ℝ)(pn:∀e,0≤ p e)(bits:E→ I→ Bool)(h:I):
 ∃ b:Bool,∃ z:E→ℝ,(∀e,0≤ z e ∧ z e≤ p e) ∧ 2*(∑e,z e)=∑e,p e ∧ load z bits h b=0:=by
 classical
 obtain ⟨a,ma⟩:=largestBit p bits h
 let u:=∑e,p e
 have un:0≤ u:=sum_nonneg (fun e _=>pn e)
 by_cases zu:u=0
 · exact ⟨false,fun _=>0,fun e=>⟨le_rfl,pn e⟩,by change 2*(∑_e:E,(0:ℝ))=u;rw[zu];simp,by simp[load]⟩
 let k:=u/(2*load p bits h a)
 have lp:0<2*load p bits h a:=lt_of_lt_of_le (lt_of_le_of_ne un (Ne.symm zu)) ma
 have kn:0≤ k:=div_nonneg un lp.le
 have ko:k≤1:=(div_le_one₀ lp).mpr ma
 let z (e:E):ℝ:=if bits e h=a then k*p e else 0
 refine ⟨!a,z,?_,?_,?_⟩
 · intro e;unfold z;split
   · exact ⟨mul_nonneg kn (pn e),by simpa only[one_mul] using mul_le_mul_of_nonneg_right ko (pn e)⟩
   · exact ⟨le_rfl,pn e⟩
 · have mass:(∑e,z e)=k*load p bits h a:=by
    unfold load;rw[mul_sum];apply sum_congr rfl;intro e _;by_cases q:bits e h=a <;>simp[z,q]
   rw[mass];change 2*(k*load p bits h a)=u;calc
    _=k*(2*load p bits h a):=by ring
    _=u:=div_mul_cancel₀ _ lp.ne'
 · unfold load;apply sum_eq_zero;intro e _;cases a <;>cases q:bits e h <;>simp[z,q]
variable [Fintype I]
/-- The selected quantity is the total model edge mass, counting each edge once. -/
noncomputable def energy (bits:E→ I→ Bool)(x y:I→ℝ)(z:E→ℝ):ℝ:=
 ∑i,(x i*y i+x i*load z bits i false+y i*load z bits i true)
def Fits (p:E→ℝ)(t:I→ℝ)(x y:I→ℝ)(z:E→ℝ):Prop:=
 (∀i,(0≤ x i ∧ x i≤ t i) ∧ (0≤ y i ∧ y i≤ t i)) ∧ (∀e,0≤ z e ∧ z e≤ p e) ∧
 2*((∑i,(x i+y i))+∑e,z e)=2*(∑i,t i)+∑e,p e
end ErdosPairedFanPolicies26

namespace ErdosPairedFanWeighted26
open Finset ErdosPairedFanPolicies26
variable {I E:Type} [Fintype I] [Fintype E]
/-- Use only the paired vertices, filling one wing and a common fraction of the opposite wings. -/
lemma inside (p:E→ℝ)(t:I→ℝ)(bits:E→ I→ Bool)(pn:∀e,0≤ p e)(tn:∀i,0≤ t i)(h:I)(maxT:∀i,t i≤ t h)
 (tp:0<∑i,t i)(us:(∑e,p e)≤2*∑i,t i):
 ∃ x y:I→ℝ,∃ z:E→ℝ,Fits p t x y z ∧ 2*energy bits x y z≤(∑e,p e)*t h:=by
 classical
 let s:=∑i,t i;let u:=∑e,p e;let k:=u/(2*s)
 have un:0≤ u:=sum_nonneg (fun e _=>pn e)
 have ds:0<2*s:=by linarith only[tp]
 have kn:0≤ k:=div_nonneg un ds.le
 have ko:k≤1:=(div_le_one₀ ds).mpr us
 have eq:k*(2*s)=u:=div_mul_cancel₀ _ ds.ne'
 refine ⟨t,fun i=>k*t i,fun _=>0,?_,?_⟩
 · refine ⟨fun i=>⟨⟨tn _,le_rfl⟩,mul_nonneg kn (tn i),?_⟩,fun e=>⟨le_rfl,pn e⟩,?_⟩
   · simpa only[one_mul] using mul_le_mul_of_nonneg_right ko (tn i)
   · rw[sum_add_distrib,←mul_sum];simp only[sum_const_zero,add_zero];change 2*(s+k*s)=2*s+u;linarith only[eq]
 · have b:(∑i,t i*(k*t i))≤(t h*k)*s:=by
    unfold s;rw[mul_sum];apply sum_le_sum;intro i _
    nlinarith only[mul_le_mul_of_nonneg_right (maxT i) (mul_nonneg kn (tn i))]
   simp only[energy,load,ite_self,sum_const_zero,mul_zero,add_zero]
   change 2*(∑i,t i*(k*t i))≤ u*t h;nlinarith only[b,congrArg (fun z:ℝ=>z*t h) eq]
/-- Mark a largest pair. Choose a half of the outside that avoids one of its wings;
then minimize the outside contribution independently in every remaining pair. -/
lemma marked (p:E→ℝ)(t:I→ℝ)(bits:E→ I→ Bool)(pn:∀e,0≤ p e)(tn:∀i,0≤ t i)(h:I):
 ∃ x y:I→ℝ,∃ z:E→ℝ,Fits p t x y z ∧ 4*energy bits x y z+(∑e,p e)*t h≤(∑e,p e)*(∑i,t i):=by
 classical
 obtain ⟨a,z,bd,mass,avoid⟩:=selectOutside p pn bits h
 choose cheap cheapC using cheapBit z bits
 let g (i:I):Bool:=if i=h then a else cheap i
 let x (i:I):ℝ:=if g i=false then t i else 0
 let y (i:I):ℝ:=if g i=true then t i else 0
 have m(i:I):x i+y i=t i:=by cases c:g i <;>simp[x,y,c]
 refine ⟨x,y,z,?_,?_⟩
 · refine ⟨?_,bd,?_⟩
   · intro i;cases c:g i <;>simp[x,y,c,tn i]
   · simp_rw[m];linarith only[mass]
 · have en:energy bits x y z=∑i,t i*load z bits i (g i):=by
    unfold energy;apply sum_congr rfl;intro i _;cases c:g i <;>simp[x,y,c]
   rw[en];let u:=∑e,p e
   have sing:u*t h=∑i:I,if i=h then u*t i else 0:=by simp
   change 4*(∑i,t i*load z bits i (g i))+u*t h≤ u*(∑i,t i)
   rw[sing,mul_sum,←sum_add_distrib,mul_sum];apply sum_le_sum;intro i _
   by_cases e:i=h
   · subst i;simp[g,avoid]
   · have c4:4*load z bits i (g i)≤ u:=by simp only[g,if_neg e];linarith only[cheapC i,mass]
     simp only[if_neg e,add_zero];nlinarith only[mul_le_mul_of_nonneg_left c4 (tn i)]
/-- The two policies meet at the threshold three times the largest wing = total wing mass. -/
theorem choose (p:E→ℝ)(t:I→ℝ)(bits:E→ I→ Bool)(pn:∀e,0≤ p e)(tn:∀i,0≤ t i)(h:I)(maxT:∀i,t i≤ t h)
 (tp:0<∑i,t i)(us:(∑e,p e)≤2*∑i,t i):
 ∃ x y:I→ℝ,∃ z:E→ℝ,Fits p t x y z ∧ 6*energy bits x y z≤(∑e,p e)*(∑i,t i):=by
 have u:0≤∑e,p e:=sum_nonneg (fun e _=>pn e)
 by_cases c:3*t h≤∑i,t i
 · obtain ⟨x,y,z,f,e⟩:=inside p t bits pn tn h maxT tp us
   exact ⟨x,y,z,f,by nlinarith only[e,mul_le_mul_of_nonneg_left c u]⟩
 · obtain ⟨x,y,z,f,e⟩:=marked p t bits pn tn h
   exact ⟨x,y,z,f,by nlinarith only[e,mul_le_mul_of_nonneg_left (le_of_not_ge c) u]⟩
lemma erdosBudget (u r e:ℝ)(un:0≤ u)(small:3*u≤4*r)(b:6*e≤ u*r):50*e≤(u+2*r)^2:=by
 nlinarith only[b,mul_nonneg (show 0≤4*r-3*u by linarith only[small]) (show 0≤3*r-u by linarith only[small,un])]
end ErdosPairedFanWeighted26

namespace ErdosPairedFanEnergy26
open Finset ErdosPairedFanPolicies26
abbrev Label (E I:Type):=E ⊕ I×Bool
noncomputable def weights {E I:Type}(x y:I→ℝ)(z:E→ℝ):Label E I→ℝ
 | .inl e=>z e
 | .inr (i,b)=>if b then y i else x i
def ok {E I:Type}[DecidableEq I](d:E→ I→ Bool):Label E I→ Label E I→ Bool
 | .inl _,.inl _=>false
 | .inl e,.inr (i,b)=>decide (d e i=b)
 | .inr (i,b),.inl e=>decide (d e i=b)
 | .inr (i,b),.inr (j,c)=>decide (i=j ∧ b≠c)
variable {I E:Type} [Fintype I] [Fintype E] [DecidableEq I]
omit [DecidableEq I] in
lemma weightSum (x y:I→ℝ)(z:E→ℝ): (∑s,weights x y z s)=(∑i,(x i+y i))+∑e,z e:=by
 rw[Fintype.sum_sum_type,Fintype.sum_prod_type];simp only[Fintype.sum_bool,weights,if_true,Bool.false_eq_true,if_false]
 rw[add_comm];congr 1;apply sum_congr rfl;intro i _;ring
private def q (d:E→ I→ Bool)(x y:I→ℝ)(z:E→ℝ)(e:E)(i:I):ℝ:=if d e i then z e*y i else z e*x i
private lemma outer (d:E→ I→ Bool)(x y:I→ℝ)(z:E→ℝ)(e:E):
 (∑t,if ok d (.inl e) t then weights x y z (.inl e)*weights x y z t else 0)=∑i,q d x y z e i:=by
 rw[Fintype.sum_sum_type,Fintype.sum_prod_type];simp only[ok,weights,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,sum_const_zero,zero_add]
 apply sum_congr rfl;intro i _;cases he:d e i <;>simp[q,he]
private lemma inner (d:E→ I→ Bool)(x y:I→ℝ)(z:E→ℝ)(i:I)(b:Bool):
 (∑t,if ok d (.inr (i,b)) t then weights x y z (.inr (i,b))*weights x y z t else 0)=
  (if b then y i else x i)*load z d i b+x i*y i:=by
 rw[Fintype.sum_sum_type,Fintype.sum_prod_type];unfold load;rw[mul_sum];congr 1
 · apply sum_congr rfl;intro e _;by_cases he:d e i=b <;>simp[ok,weights,he]
 · cases b <;>simp[ok,weights,Finset.sum_ite_eq,mul_comm]
omit [DecidableEq I] in
private lemma outsideCharge (d:E→ I→ Bool)(x y:I→ℝ)(z:E→ℝ):
 (∑e,∑i,q d x y z e i)=∑i,(x i*load z d i false+y i*load z d i true):=by
 rw[sum_comm];apply sum_congr rfl;intro i _;unfold load;rw[mul_sum,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro e _;cases he:d e i <;>simp[q,he,mul_comm]
theorem modelEnergy (d:E→ I→ Bool)(x y:I→ℝ)(z:E→ℝ):
 (∑s,∑t,if ok d s t then weights x y z s*weights x y z t else 0)=2*energy d x y z:=by
 rw[Fintype.sum_sum_type,Fintype.sum_prod_type];simp_rw[outer,inner];rw[outsideCharge];unfold energy
 simp only[Fintype.sum_bool,if_true,Bool.false_eq_true,if_false];rw[←sum_add_distrib,mul_sum]
 apply sum_congr rfl;intro i _;ring
end ErdosPairedFanEnergy26

namespace ErdosPairedFanFloor26
open Finset SimpleGraph
variable {V:Type} [Fintype V] [DecidableEq V]
omit [Fintype V] in
lemma edges_mono (G:SimpleGraph V)[DecidableRel G.Adj]{T S:Finset V}(sub:T⊆S):
 (G.induce (T:Set V)).edgeSet.ncard≤(G.induce (S:Set V)).edgeSet.ncard:=by
 classical
 have et:=OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G T
 have es:=OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G S
 have c:(∑i∈T,(T.filter (G.Adj i)).card)≤∑i∈S,(S.filter (G.Adj i)).card:=by
  calc
   _≤∑i∈T,(S.filter (G.Adj i)).card:=sum_le_sum (fun i _=>card_le_card (filter_subset_filter _ sub))
   _≤_:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
 omega
lemma from_set (G:SimpleGraph V)[DecidableRel G.Adj](S:Set V)(sz:Fintype.card V≤2*S.ncard+1)
 (edge:50*(G.induce S).edgeSet.ncard≤ Fintype.card V^2):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 have b:Fintype.card V/2≤ S.toFinset.card:=by rw[←Set.ncard_eq_toFinset_card'];omega
 obtain ⟨T,ts,c⟩:=Finset.exists_subset_card_eq b
 have e:=edges_mono G ts
 rw[Set.coe_toFinset]at e
 exact ⟨T,c,le_trans (Nat.mul_le_mul_left 50 e) edge⟩
end ErdosPairedFanFloor26

namespace ErdosPairedFanFinite26
open Finset SimpleGraph ErdosKempeFiber26 ErdosPairedFanEnergy26 ErdosPairedFanPolicies26
variable {V E I:Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I]
lemma total (f:V→ Label E I)(balanced:∀i:I,count f (.inr (i,false))=count f (.inr (i,true))):
 (Fintype.card V:ℝ)=2*(∑i:I,count f (.inr (i,false)))+∑e:E,count f (.inl e):=by
 classical
 have m:(Fintype.card V:ℝ)=∑s,count f s:=by simpa using sum_fiber f (fun _=>1)
 rw[Fintype.sum_sum_type,Fintype.sum_prod_type]at m;simp only[Fintype.sum_bool]at m
 have s:(∑i:I,(count f (.inr (i,true))+count f (.inr (i,false))))=2*∑i:I,count f (.inr (i,false)):=by
  rw[mul_sum];apply sum_congr rfl;intro i _;rw[←balanced i];ring
 linarith only[m,s]
/-- Complete floor-half conclusion for arbitrary graphs mapping to a balanced
paired fan whose outside mass is at most two fifths. -/
theorem low [DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](d:E→ I→ Bool)(f:V→ Label E I)
 (map:∀u v,G.Adj u v → ok d (f u) (f v)=true)
 (balanced:∀i:I,count f (.inr (i,false))=count f (.inr (i,true)))
 (small:5*(∑e:E,count f (.inl e))≤2*(Fintype.card V:ℝ)):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 let t (i:I):ℝ:=count f (.inr (i,false));let p (e:E):ℝ:=count f (.inl e)
 let r:=∑i,t i;let u:=∑e,p e;let n:ℝ:=Fintype.card V
 have tot:n=2*r+u:=total f balanced
 have pn(e:E):0≤ p e:=by unfold p count;positivity
 have tn(i:I):0≤ t i:=by unfold t count;positivity
 have un:0≤ u:=sum_nonneg (fun e _=>pn e)
 have us:3*u≤4*r:=by change 5*u≤2*n at small;linarith only[tot,small]
 by_cases nv:Fintype.card V=0
 · obtain ⟨T,ts,tc⟩:=ErdosRealRounding.round_to G (fun _=>0) 0 (by norm_num) (by intro;simp) (by simp[nv]) (by simp)
   refine ⟨T,ts,?_⟩;have k:(G.induce (T:Set V)).edgeSet.ncard≤0:=by exact_mod_cast tc
   omega
 have np:0<n:=by unfold n;exact_mod_cast Nat.pos_of_ne_zero nv
 have rp:0<r:=by linarith only[np,tot,us,un]
 have ni:(univ:Finset I).Nonempty:=by
  by_contra! h;have em:(univ:Finset I)=∅:=by simpa only[Finset.not_nonempty_iff_eq_empty] using h
  have rz:r=0:=by change (∑i∈(univ:Finset I),t i)=0;rw[em];simp
  linarith only[rz,rp]
 obtain ⟨h,_,hx⟩:=Finset.exists_max_image (univ:Finset I) t ni
 obtain ⟨x,y,z,⟨xy,zz,sz⟩,en⟩:=ErdosPairedFanWeighted26.choose p t d pn tn h (fun i=>hx i (mem_univ i)) rp (by change u≤2*r;linarith only[us,un])
 have energyCap:50*energy d x y z≤ n^2:=by
  rw[tot,add_comm];exact ErdosPairedFanWeighted26.erdosBudget u r _ un us en
 have wn(s:Label E I):0≤ weights x y z s:=by
  cases s with
  | inl e=>exact (zz e).1
  | inr a=>obtain ⟨i,b⟩:=a;cases b
           · exact (xy i).1.1
           · exact (xy i).2.1
 have wc(s:Label E I):weights x y z s≤ count f s:=by
  cases s with
  | inl e=>exact (zz e).2
  | inr a=>obtain ⟨i,b⟩:=a;cases b
           · exact (xy i).1.2
           · rw[←balanced i];exact (xy i).2.2
 have mass:(Fintype.card V:ℝ)≤2*∑s,weights x y z s:=by rw[weightSum];change n≤_;change _=2*r+u at sz;linarith only[tot,sz]
 have cg:(∑s,∑j,if ok d s j then weights x y z s*weights x y z j else 0)≤2*(n^2/50):=by rw[modelEnergy];linarith only[energyCap]
 obtain ⟨T,ts,tc⟩:=ErdosFiniteHostFiber26.transfer G f (ok d) map _ wn wc mass (n^2/50) (by positivity) cg
 refine ⟨T,ts,?_⟩;have b:(50:ℝ)*((G.induce (T:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by change _≤ n^2;linarith only[tc]
 exact_mod_cast b
end ErdosPairedFanFinite26

namespace ErdosPairedFanJoin26
open Finset SimpleGraph ErdosKempeFiber26 ErdosPairedFanEnergy26
variable {V E I:Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E] [DecidableEq I]
def outer : Label E I→ Bool
 | .inl _=>true
 | .inr _=>false
noncomputable def U (f:V→ Label E I):Finset V:=univ.filter (fun v=>outer (f v)=true)
omit [DecidableEq V] in
lemma cardU (f:V→ Label E I): ((U f).card:ℝ)=∑e:E,count f (.inl e):=by
 classical
 calc
  _=∑v,if outer (f v) then (1:ℝ) else 0:=by rw[←sum_filter];simp[U]
  _=∑s,count f s*(if outer s then (1:ℝ) else 0):=sum_fiber f (fun s=>if outer s then 1 else 0)
  _=_:=by rw[Fintype.sum_sum_type];simp[outer]
omit [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E] in
lemma independent (G:SimpleGraph V)(d:E→ I→ Bool)(f:V→ Label E I)(map:∀u v,G.Adj u v → ok d (f u) (f v)=true):
 G.IsIndepSet ((U f:Set V)):=by
 classical
 intro i hi j hj _ ed
 have a:outer (f i)=true:=(mem_filter.mp hi).2;have b:outer (f j)=true:=(mem_filter.mp hj).2
 have k:=map i j ed;cases ci:f i <;>cases cj:f j <;>simp_all[ok,outer]
/-- Complete finite theorem. Sparse-half failure forces the outside independent
set below two fifths; the two paired-fan policies close that remaining range. -/
theorem sparseUsing (G:SimpleGraph V)[DecidableRel G.Adj]
 (indep_bound:(∀S:Set V,2*S.ncard+1≥ Fintype.card V → Fintype.card V^2<50*(G.induce S).edgeSet.ncard) →
  ∀T:Set V,G.IsIndepSet T → 5*T.ncard<2*Fintype.card V)(d:E→ I→ Bool)(f:V→ Label E I)
 (map:∀u v,G.Adj u v → ok d (f u) (f v)=true)
 (balanced:∀i:I,count f (.inr (i,false))=count f (.inr (i,true))):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 by_contra absent
 have bad (S:Set V)(sz:2*S.ncard+1≥ Fintype.card V):Fintype.card V^2<50*(G.induce S).edgeSet.ncard:=by
  by_contra! e;exact absent (ErdosPairedFanFloor26.from_set G S sz e)
 have b:=indep_bound bad (U f:Set V) (independent G d f map)
 rw[Set.ncard_coe_finset]at b
 have w:(5:ℝ)*((U f).card:ℝ)≤2*(Fintype.card V:ℝ):=by exact_mod_cast b.le
 rw[cardU f]at w;exact absent (ErdosPairedFanFinite26.low G d f map balanced w)
end ErdosPairedFanJoin26

end OMA.R_Erdos128_erdos_128_R4_H2_R6_H1

open OMA.R_Erdos128_erdos_128_R4_H2_R6_H1 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R6.H1 := by
  intro V inst dv G tf E I ie ii de di bits f compatible balanced
  classical
  apply ErdosPairedFanJoin26.sparseUsing G
    (fun bad T independent => OMA.R_Erdos128_erdos_128_R4.five_mul_indep_lt_two_mul_card G tf bad T independent) bits f
  · intro a b edge
    have h := compatible a b edge
    cases ha : f a <;> cases hb : f b <;>
      simpa only [ha, hb, ErdosPairedFanEnergy26.ok] using h
  · intro i
    unfold ErdosKempeFiber26.count
    exact_mod_cast balanced i

import OMAReductions.R_Erdos128_erdos_128_R4_H2_R4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# Every heavy bipartite shore of a sparse-half counterexample is internally expensive

This reduction isolates a cut obstruction strengthening @faddat's minimum-counterexample core (#244605).
The new obstruction applies even without minimality or even order: in a triangle-free
counterexample each cut with a bipartite side of at least half the vertices has more
than 3 n²/100 internal edges across the two sides. There is no hypothesis on the
opposite side. The unrestricted problem is not solved.

The weighted argument generalizes the matching calculation in Ivan Reznikov,
*Sparse Halves of Graphs Homomorphic to the Clebsch Graph*, Lemma 3.1.
A real version of two-coordinate pipage rounding follows @bigdegenenergy (#260573)
and @damred (#344721); the edge count uses the merged R4 degree-sum identity.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R4_H1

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

namespace ErdosBipartiteIntrinsic26
namespace Moment
open Finset
variable {V:Type}[Fintype V]
abbrev Wt(V:Type):=V→ℝ
abbrev Mat(V:Type):=V→ V→ℤ
abbrev totalW(w:Wt V):ℝ:=∑i,w i
def qval(A:Mat V)(w:Wt V):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
def form (A:Mat V)(x y:Wt V):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
def dotA (A:Mat V)(k:V)(x:Wt V):ℝ:=∑j,(A k j:ℝ)*x j
theorem formSwap (A:Mat V)(s:∀i j,A i j=A j i)(x y:Wt V):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat V)(x y z:Wt V):form A (fun i=>x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat V)(x y z:Wt V):form A x (fun i=>y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
end Moment
namespace Shrink
open Finset Moment
variable {V:Type}[Fintype V]
abbrev Sol(A:Mat V)(w:Wt V):Prop:=∃x:Wt V,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
theorem scaleQ(A:Mat V)(x:Wt V)(t:ℝ):qval A (fun i=>t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
/-- The selected vector need not be the indicator of a single subset; the
maximum allowed load and the cost may be any actual fractional vector. -/
theorem scaleDown(A:Mat V)(w y:Wt V)(nn:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)
 (big:totalW w≤2*totalW y)(afford:25*qval A y≤4*(totalW y)^2):Sol A w:=by
 have wp:0≤ totalW w:=sum_nonneg fun i _=>nn i
 by_cases zero:totalW y=0
 · have wz:totalW w=0:=by linarith
   refine ⟨fun _=>0,fun i=>⟨le_rfl,nn i⟩,?_,?_⟩ <;> simp [wz,totalW,qval]
 · have yp:0<totalW y:=lt_of_le_of_ne (sum_nonneg (s:=univ) (f:=y) fun i _=>(box i).1) (Ne.symm zero)
   let t:=totalW w/(2*totalW y)
   have tp:0≤ t:=div_nonneg wp (by positivity)
   have tt:t≤1:=by unfold t;exact (div_le_one₀ (by positivity)).mpr big
   have mul:t*(2*totalW y)=totalW w:=by unfold t;field_simp
   refine ⟨fun i=>t*y i,fun i=>⟨mul_nonneg tp (box i).1,(mul_le_of_le_one_left (box i).1 tt).trans (box i).2⟩,?_,?_⟩
   · unfold totalW;rw[←mul_sum];linarith only[mul]
   · rw[scaleQ];have h:=mul_le_mul_of_nonneg_left afford (sq_nonneg t)
     calc 25*(t^2*qval A y) = t^2*(25*qval A y) :=by ring
          _ ≤ t^2*(4*(totalW y)^2):=h
          _ = (t*(2*totalW y))^2:=by ring
          _ = (totalW w)^2:=by rw[mul]
end Shrink
namespace Tangent
open Finset Moment Shrink
variable {V:Type}[Fintype V]
private theorem scaledLeft(A:Mat V)(x y:Wt V)(t:ℝ):form A (fun i=>t*x i) y=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem scaledRight(A:Mat V)(x y:Wt V)(t:ℝ):form A x (fun i=>t*y i)=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem mixed(A:Mat V)(sy:∀i j,A i j=A j i)(x y:Wt V)(t:ℝ):
 qval A (fun i=>x i+t*y i)=qval A x+2*t*form A x y+t^2*qval A y:=by
 change form A (fun i=>x i+t*y i) (fun i=>x i+t*y i)=form A x x+2*t*form A x y+t^2*form A y y
 rw[formAddL,formAddR,formAddR,scaledRight,scaledRight,scaledLeft,scaledLeft,formSwap A sy y x];ring
theorem product(A:Mat V)(sy:∀i j,A i j=A j i)(w u v:Wt V)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zeroU:qval A u=0)(zeroV:qval A v=0)(big:totalW w≤2*(totalW u+totalW v))(no:¬Sol A w):
 2*totalW u<totalW w ∧ 2*(totalW v)*(totalW w)^2<(50*totalW w-100*totalW u)*form A u v:=by
 have ux:∀i,0≤ u i ∧ u i≤ w i:=fun i=>⟨un i,by linarith only[box i,vn i]⟩
 have small:2*totalW u<totalW w:=by
  by_contra! h;apply no;apply scaleDown A w u wn ux h;rw[zeroU,mul_zero];exact mul_nonneg (by norm_num) (sq_nonneg _)
 have pos:0<totalW v:=by linarith only[small,big]
 let t:ℝ:=(totalW w/2-totalW u)/totalW v
 have tp:0≤ t:=div_nonneg (by linarith only[small]) pos.le
 have tt:t≤1:=by unfold t;apply (div_le_one₀ pos).mpr;linarith only[big]
 have tm:t*totalW v=totalW w/2-totalW u:=div_mul_cancel₀ _ pos.ne'
 have actual:(totalW w)^2<25*qval A (fun i=>u i+t*v i):=by
  apply lt_of_not_ge;intro affordable;apply no
  refine ⟨_,fun i=>⟨add_nonneg (un i) (mul_nonneg tp (vn i)),(add_le_add_right (mul_le_of_le_one_left (vn i) tt) (u i)).trans (box i)⟩,?_,affordable⟩
  simp only[totalW,sum_add_distrib,←mul_sum];linarith only[tm]
 rw[mixed A sy,zeroU,zeroV]at actual
 have h:=mul_lt_mul_of_pos_right actual pos
 have eq:=congrArg (fun q:ℝ=>q*form A u v) tm
 exact ⟨small,by nlinarith only[h,eq]⟩
end Tangent
namespace Bip
open Finset Moment Shrink
variable {V:Type}[Fintype V]
abbrev Independent(A:Mat V)(v:Wt V):Prop:=∀i j,A i j=0 ∨ v i=0 ∨ v j=0
private theorem zeroQ(A:Mat V)(v:Wt V)(ind:Independent A v):qval A v=0:=by
 unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;rcases ind i j with h|h|h <;> simp[h]
private theorem addMass(u v:Wt V):totalW (fun i=>u i+v i)=totalW u+totalW v:=by simp[totalW,sum_add_distrib]
private theorem scaleForm(A:Mat V)(x y:Wt V)(a:ℝ):form A x (fun i=>a*y i)=a*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem mixed(A:Mat V)(sy:∀i j,A i j=A j i)(l m:Wt V)(a:ℝ):
 qval A (fun i=>l i+a*m i)=qval A l+2*a*form A m l+a^2*qval A m:=by
 change form A _ _=form A l l+2*a*form A m l+a^2*form A m m
 rw[formAddL,formAddR,formAddR,scaleForm,formSwap A sy (fun i=>a*m i) l,scaleForm,formSwap A sy l m]
 rw[show form A (fun i=>a*m i) (fun i=>a*m i)=a^2*form A m m from scaleQ A m a];ring
private theorem heavy(A:Mat V)(sy:∀i j,A i j=A j i)(w u v:Wt V)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(ui:Independent A u)(vi:Independent A v)(sw:totalW w=10)(t:ℝ)(ht:0≤ t)
 (hs:totalW u+totalW v=5+t)(ord:totalW v≤ totalW u)(no:¬Sol A w):4*t<(5-t)*(form A u v-2):=by
 have R:=Tangent.product A sy w u v wn un vn box (zeroQ A u ui) (zeroQ A v vi) (by linarith only[sw,hs,ht]) no
 rw[sw]at R
 have pos:0<5-totalW u:=by linarith only[R.1]
 have z:2*t<(5-totalW u)*(form A u v-2):=by nlinarith only[R.2,hs]
 have p:0<form A u v-2:=pos_of_mul_pos_right (lt_of_le_of_lt (by linarith only[ht]) z) pos.le
 have m:=mul_nonneg (show 0≤ totalW u-totalW v by linarith only[ord]) p.le
 nlinarith only[z,m,congrArg (fun x:ℝ=>x*(form A u v-2)) hs]
private theorem cheapLow(A:Mat V)(sy:∀i j,A i j=A j i)(w l m:Wt V)(ln:∀i,0≤ l i)(mn:∀i,0≤ m i)(box:∀i,l i+m i≤ w i)
 (ind:Independent A m)(low:∀i,m i≠0→2*dotA A i l≤ totalW l)(sw:totalW w=10)(t:ℝ)(tp:0≤ t)(sl:totalW l=5-t)
 (mp:0<totalW m)(mt:t≤ totalW m)(no:¬Sol A w):4<qval A l+t*totalW l:=by
 let s:=t/totalW m
 have sp:0≤ s:=div_nonneg tp mp.le
 have s1:s≤1:=(div_le_one₀ mp).mpr mt
 have sm:s*totalW m=t:=div_mul_cancel₀ _ mp.ne'
 have energy:4<qval A (fun i=>l i+s*m i):=by
  apply lt_of_not_ge;intro afford;apply no
  refine ⟨_,fun i=>⟨add_nonneg (ln i) (mul_nonneg sp (mn i)),(add_le_add_right (mul_le_of_le_one_left (mn i) s1) (l i)).trans (box i)⟩,?_,?_⟩
  · rw[addMass,sw];simp only[totalW,←mul_sum]at sm ⊢;change totalW l+s*(∑i,m i)=10/2;rw[sl,sm];ring
  · rw[sw];linarith only[afford]
 have cross:2*form A m l≤ totalW m*totalW l:=by
  calc
   _=∑i,m i*(2*dotA A i l):=by
    unfold form dotA;rw[mul_sum];apply sum_congr rfl;intro i _;simp only[mul_sum];apply sum_congr rfl;intro j _;ring
   _≤∑i,m i*totalW l:=by
    apply sum_le_sum;intro i _;by_cases v:m i=0
    · simp[v]
    · exact mul_le_mul_of_nonneg_left (low i v) (mn i)
   _=_:=by simp only[totalW,sum_mul]
 rw[mixed A sy,zeroQ A m ind,mul_zero,add_zero]at energy
 have e:=mul_le_mul_of_nonneg_left cross sp
 nlinarith only[energy,e,congrArg (fun z:ℝ=>z*totalW l) sm]
private theorem constants(E F t:ℝ)(_tn:0≤ t)(s:0<5-t)(fp:0≤ F)(h:4*t<(5-t)*(E-2))
 (l:t≤1→4<2*F+t*(5-t)):3<E+F:=by
 by_contra! no
 have h':4*t<(5-t)*(1-F):=lt_of_lt_of_le h (mul_le_mul_of_nonneg_left (by linarith only[no]) s.le)
 by_cases g:t≤1
 · have q:=mul_lt_mul_of_pos_left (l g) s
   have c:=mul_nonneg (sub_nonneg.mpr g) (show 0≤ t^2-9*t+10 by nlinarith only[sq_nonneg t,g]);nlinarith only[q,h',c]
 · nlinarith only[h',mul_nonneg s.le fp,g]
/-- The selected heavy shore is the union of any two independent color classes.
Forbid a sparse half and its internal edge cost plus the light cost exceeds three.
Only the chosen *heavy* shore needs a bipartition. -/
theorem ordered(A:Mat V)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(w u v l:Wt V)
 (un:∀i,0≤ u i)(vn:∀i,0≤ v i)(ln:∀i,0≤ l i)(part:∀i,w i=u i+v i+l i)(ui:Independent A u)(vi:Independent A v)
 (alpha:∀z:Wt V,(∀i,0≤ z i ∧ z i≤ w i)→ Independent A z→ totalW z≤4)
 (apart:∀i j,A i j≠0→ dotA A i l+dotA A j l≤ totalW l)(sw:totalW w=10)(big:5≤ totalW u+totalW v)(no:¬Sol A w):
 3<form A u v+qval A l/2:=by
 classical
 let t:=totalW u+totalW v-5
 have hs:totalW u+totalW v=5+t:=by unfold t;ring
 have tp:0≤ t:=sub_nonneg.mpr big
 have wn(i):0≤ w i:=(part i).ge.trans' (add_nonneg (add_nonneg (un i) (vn i)) (ln i))
 have area:totalW u+totalW v+totalW l=10:=by calc
  _=totalW (fun i=>u i+v i+l i):=by rw[addMass,addMass]
  _=10:=by rwa[←show w=(fun i=>u i+v i+l i) from funext part]
 have sl:totalW l=5-t:=by linarith only[hs,area]
 have box(i):u i+v i≤ w i:=by rw[part];linarith only[ln i]
 have h:4*t<(5-t)*(form A u v-2):=by
  by_cases z:totalW v≤ totalW u
  · exact heavy A sy w u v wn un vn box ui vi sw t tp hs z no
  · rw[formSwap A sy u v];exact heavy A sy w v u wn vn un (fun i=>by rw[add_comm];exact box i) vi ui sw t tp (by linarith only[hs]) (le_of_not_ge z) no
 have au:=alpha u (fun i=>⟨un i,by linarith only[box i,vn i]⟩) ui
 have av:=alpha v (fun i=>⟨vn i,by linarith only[box i,un i]⟩) vi
 have fp:0≤ qval A l/2:=by apply div_nonneg _ (by norm_num);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;exact mul_nonneg (mul_nonneg (by exact_mod_cast an i j) (ln i)) (ln j)
 apply constants _ _ t tp (by linarith only[hs,au,av]) fp h;intro small
 let cut(i:V):Prop:=totalW l<2*dotA A i l
 let high:Wt V:=fun i=>if cut i then u i+v i else 0
 let a:Wt V:=fun i=>if cut i then 0 else u i
 let b:Wt V:=fun i=>if cut i then 0 else v i
 have ap(i):0≤ a i:=by by_cases z:cut i <;>simp[a,z,un i]
 have bp(i):0≤ b i:=by by_cases z:cut i <;>simp[b,z,vn i]
 have aa(i):a i≤ u i:=by by_cases z:cut i <;>simp[a,z,un i]
 have bb(i):b i≤ v i:=by by_cases z:cut i <;>simp[b,z,vn i]
 have zero(x y:Wt V)(px:∀i,0≤ x i)(xy:∀i,x i≤ y i)(ind:Independent A y):Independent A x:=by
  intro i j;rcases ind i j with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (le_antisymm ((xy i).trans_eq h) (px i)))
  · exact Or.inr (Or.inr (le_antisymm ((xy j).trans_eq h) (px j)))
 have indH:Independent A high:=by
  intro i j;by_cases z:A i j=0
  · exact Or.inl z
  · by_cases hi:cut i
    · have nj:¬cut j:=by intro hj;have d:=apart i j z;unfold cut at hi hj;linarith
      exact Or.inr (Or.inr (by simp[high,nj]))
    · exact Or.inr (Or.inl (by simp[high,hi]))
 have ac:=alpha high (fun i=>by by_cases z:cut i <;> simp [high,z,wn i,box i,add_nonneg (un i) (vn i)]) indH
 have mass:totalW a+totalW b+totalW high=5+t:=by
  rw[←addMass,←addMass,←hs,←addMass];apply congrArg totalW;funext i;by_cases z:cut i <;>simp[a,b,high,z]
 have lowbound(x:Wt V)(e:∀i,cut i→ x i=0):∀i,x i≠0→2*dotA A i l≤ totalW l:=by intro i h;exact le_of_not_gt (fun z=>h (e i z))
 have choose(m:Wt V)(mn:∀i,0≤ m i)(cap:∀i,l i+m i≤ w i)(ind:Independent A m)(low:∀i,cut i→ m i=0)(ok:1+t≤2*totalW m):4<2*(qval A l/2)+t*(5-t):=by
  have d:=cheapLow A sy w l m ln mn cap ind (lowbound m low) sw t tp sl (by linarith only[ok,tp]) (by linarith only[ok,small]) no
  rw[sl]at d;linarith only[d]
 by_cases more:totalW b≤ totalW a
 · exact choose a ap (fun i=>by linarith only[part i,aa i,vn i]) (zero a u ap aa ui) (fun i z=>by simp[a,z]) (by linarith only[ac,mass,more])
 · exact choose b bp (fun i=>by linarith only[part i,bb i,un i]) (zero b v bp bb vi) (fun i z=>by simp[b,z]) (by linarith only[ac,mass,more])
end Bip
end ErdosBipartiteIntrinsic26

namespace ErdosFiniteBipShore26
open Finset SimpleGraph ErdosBipartiteIntrinsic26.Moment ErdosBipartiteIntrinsic26.Shrink ErdosBipartiteIntrinsic26.Bip
variable {V:Type}[Fintype V][DecidableEq V]
abbrev Bad(G:SimpleGraph V):Prop:=∀T:Set V,2*T.ncard+1≥ Fintype.card V→ Fintype.card V^2<50*(G.induce T).edgeSet.ncard
private def mat(G:SimpleGraph V)[DecidableRel G.Adj]:Mat V:=fun i j=>if G.Adj i j then 1 else 0
omit [Fintype V] [DecidableEq V] in
private theorem ms(G:SimpleGraph V)[DecidableRel G.Adj](i j:V):mat G i j=mat G j i:=by
 by_cases g:G.Adj i j
 · simp [mat,g,g.symm]
 · have g':¬G.Adj j i:=fun h=>g h.symm
   simp [mat,g,g']
omit [Fintype V] [DecidableEq V] in
private theorem mp(G:SimpleGraph V)[DecidableRel G.Adj](i j:V):0≤ mat G i j:=by unfold mat;split <;> decide
private def flag(r:ℝ)(S:Finset V)(i:V):ℝ:=if i∈S then r else 0
private theorem mass(r:ℝ)(S:Finset V):totalW (flag r S)=r*S.card:=by classical simp [totalW,flag,mul_comm]
omit [DecidableEq V] in
private theorem actual(G:SimpleGraph V)[DecidableRel G.Adj](x:V→ℝ):qval (mat G) x=∑i,∑j,if G.Adj i j then x i*x j else 0:=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;by_cases g:G.Adj i j <;>simp[mat,g]
private theorem edges(G:SimpleGraph V)[DecidableRel G.Adj](r:ℝ)(S:Finset V):qval (mat G) (flag r S)=r^2*(2*((G.induce (S:Set V)).edgeSet.ncard:ℝ)):=by
 classical
 have x:flag r S=fun i=>r*flag 1 S i:=by funext i;by_cases hi:i∈S <;>simp[flag,hi]
 rw[x,scaleQ,actual];apply congrArg (r^2*·)
 have eq:=OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G S
 rw[←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_mul,eq,Nat.cast_sum]
 have item(i j:V):(if G.Adj i j then flag 1 S i*flag 1 S j else 0)=(if i∈S then (if j∈S then if G.Adj i j then (1:ℝ) else 0 else 0) else 0):=by unfold flag;split_ifs <;>norm_num
 simp_rw[item];simp
omit [Fintype V] in
private theorem support(G:SimpleGraph V)[DecidableRel G.Adj](r:ℝ)(S:Finset V)(ind:G.IsIndepSet (S:Set V)):Independent (mat G) (flag r S):=by
 intro i j;by_cases hi:i∈S <;>by_cases hj:j∈S
 · have u:¬G.Adj i j:=fun h=>ind hi hj h.ne h
   exact Or.inl (by simp[mat,u])
 · exact Or.inr (Or.inr (by simp[flag,hj]))
 · exact Or.inr (Or.inl (by simp[flag,hi]))
 · exact Or.inr (Or.inl (by simp[flag,hi]))
private theorem noCommon(G:SimpleGraph V)[DecidableRel G.Adj](tf:G.CliqueFree 3)(l:Wt V)(ln:∀i,0≤ l i):∀i j,mat G i j≠0→ dotA (mat G) i l+dotA (mat G) j l≤ totalW l:=by
 classical
 intro i j edge;have g:G.Adj i j:=by by_contra h;simp[mat,h]at edge
 unfold dotA totalW;rw[←sum_add_distrib];apply sum_le_sum;intro k _
 by_cases a:G.Adj i k <;>by_cases b:G.Adj j k
 · exact False.elim (tf _ (SimpleGraph.is3Clique_iff.mpr ⟨i,j,k,g,a,b,rfl⟩))
 · simp[mat,a,b]
 · simp[mat,a,b]
 · simp[mat,a,b,ln]
omit [DecidableEq V] in
private theorem together(G:SimpleGraph V)[DecidableRel G.Adj](u v:Wt V)(ui:Independent (mat G) u)(vi:Independent (mat G) v):qval (mat G) (fun i=>u i+v i)=2*form (mat G) u v:=by
 change form _ _ _=2*form _ u v;rw[formAddL,formAddR,formAddR,formSwap _ (ms G) v u]
 have z(x:Wt V)(ind:Independent (mat G) x):form (mat G) x x=0:=by apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;rcases ind i j with g|g|g <;>simp[g]
 rw[z u ui,z v vi];ring
omit [DecidableEq V] in
private theorem alpha(G:SimpleGraph V)[DecidableRel G.Adj](tf:G.CliqueFree 3)(bad:Bad G)(r:ℝ)(rp:0≤ r)(rn:r*(Fintype.card V:ℝ)=10)(z:Wt V)
 (bd:∀i,0≤ z i ∧ z i≤ r)(ind:Independent (mat G) z):totalW z≤4:=by
 classical
 let P:=univ.filter (fun i=>z i≠0)
 have independent:G.IsIndepSet (P:Set V):=by
  intro i hi j hj _ g;rcases ind i j with h|h|h
  · simp[mat,g]at h
  · exact (mem_filter.mp hi).2 h
  · exact (mem_filter.mp hj).2 h
 have c:=OMA.R_Erdos128_erdos_128_R4.five_mul_indep_lt_two_mul_card G tf bad P independent
 rw[Set.ncard_coe_finset]at c
 have cr:(5:ℝ)*P.card≤2*(Fintype.card V:ℝ):=by exact_mod_cast c.le
 have bound:totalW z≤(P.card:ℝ)*r:=calc
  _=∑i∈P,z i:=by unfold totalW P;rw[sum_filter];apply sum_congr rfl;intro i _;by_cases e:z i=0 <;>simp[e]
  _≤∑_i∈P,r:=sum_le_sum (fun i _=>(bd i).2)
  _=_:=by simp
 nlinarith only[bound,mul_le_mul_of_nonneg_right cr rp,rn]
private theorem noReal(G:SimpleGraph V)[DecidableRel G.Adj](bad:Bad G)(r:ℝ)(rp:0<r)(rn:r*(Fintype.card V:ℝ)=10):¬Sol (mat G) (fun _=>r):=by
 classical
 intro sol;obtain ⟨x,bd,sum,cost⟩:=sol
 have sw:totalW (fun _:V=>r)=10:=by simp only[totalW,sum_const,card_univ,nsmul_eq_mul];linarith only[rn]
 rw[sw]at sum cost
 let y:V→ℝ:=fun i=>x i/r
 have box(i):0≤ y i ∧ y i≤1:=⟨div_nonneg (bd i).1 rp.le,(div_le_one₀ rp).mpr (bd i).2⟩
 have sz:(∑i,y i)=(Fintype.card V:ℝ)/2:=by
  change (∑i,x i/r)=_;rw[←sum_div];apply (div_eq_iff rp.ne').mpr;change totalW x=_;linarith only[sum,rn]
 have eq:x=fun i=>r*y i:=by funext i;unfold y;field_simp
 have energy:=cost;rw[eq,scaleQ]at energy
 have lim:25*qval (mat G) y≤(Fintype.card V:ℝ)^2:=by
  apply le_of_mul_le_mul_left (a:=r^2) _ (sq_pos_of_pos rp)
  nlinarith only[energy,congrArg (fun q:ℝ=>q^2) rn]
 rw[actual]at lim
 obtain ⟨S,sc,ec⟩:=ErdosRealRounding.round_to G y ((Fintype.card V:ℝ)^2/50) (by positivity) box sz.ge (by linarith only[lim])
 have ch:(50:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith only[ec]
 have ch':50*(G.induce (S:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by exact_mod_cast ch
 exact (not_lt_of_ge ch') (bad (S:Set V) (by rw[Set.ncard_coe_finset,sc];omega))
/-- In a bad triangle-free graph, every cut with a bipartite heavier shore has
more than `3n²/100` internal edges, summed over the two shores. -/
theorem obstruction(G:SimpleGraph V)[DecidableRel G.Adj](tf:G.CliqueFree 3)(bad:Bad G)(U B:Finset V)(dj:Disjoint U B)
 (ui:G.IsIndepSet (U:Set V))(bi:G.IsIndepSet (B:Set V))(big:Fintype.card V≤2*(U∪B).card):
 3*Fintype.card V^2<100*((G.induce ((U∪B:Finset V):Set V)).edgeSet.ncard+(G.induce ((univ\(U∪B):Finset V):Set V)).edgeSet.ncard):=by
 classical
 let L:=univ\(U∪B)
 let n:ℝ:=Fintype.card V
 have nz:0<Fintype.card V:=by
  have p:=OMA.R_Erdos128_erdos_128_R4.five_mul_indep_lt_two_mul_card G tf bad ∅ (by intro i hi;cases hi)
  simp only[Set.ncard_empty,mul_zero]at p;omega
 have np:0<n:=by dsimp only[n];exact_mod_cast nz
 let r:ℝ:=10/n
 have rp:0<r:=div_pos (by norm_num) np
 have rn:r*n=10:=div_mul_cancel₀ _ np.ne'
 have sw:totalW (fun _:V=>r)=10:=by simp only[totalW,sum_const,card_univ,nsmul_eq_mul];change n*r=10;nlinarith only[rn]
 have nn(S:Finset V)(i):0≤ flag r S i:=by by_cases h:i∈S <;>simp[flag,h,rp.le]
 have ab:flag r (U∪B)=fun i=>flag r U i+flag r B i:=by
  funext i;by_cases u:i∈U <;>by_cases b:i∈B
  · exact False.elim (Finset.disjoint_left.mp dj u b)
  all_goals simp[flag,u,b]
 have part(i):r=flag r U i+flag r B i+flag r L i:=by
  change r=(fun i=>flag r U i+flag r B i) i+_;rw[←ab];by_cases h:i∈U∪B <;>simp[flag,L,h]
 have heavy:5≤ totalW (flag r U)+totalW (flag r B):=by
  rw[←show totalW (fun i=>flag r U i+flag r B i)=totalW (flag r U)+totalW (flag r B) by simp[totalW,sum_add_distrib],←ab,mass]
  have big':n≤2*((U∪B).card:ℝ):=by dsimp only[n];exact_mod_cast big
  nlinarith only[mul_le_mul_of_nonneg_left big' rp.le,rn]
 have d:=ordered (mat G) (ms G) (mp G) (fun _=>r) (flag r U) (flag r B) (flag r L) (nn U) (nn B) (nn L) part (support G r U ui) (support G r B bi)
  (alpha G tf bad r rp.le rn) (noCommon G tf _ (nn L)) sw heavy (noReal G bad r rp rn)
 have hc:=together G _ _ (support G r U ui) (support G r B bi);rw[←ab,edges]at hc;rw[edges]at d
 by_contra! h
 have h':100*(((G.induce ((U∪B:Finset V):Set V)).edgeSet.ncard:ℝ)+((G.induce (L:Set V)).edgeSet.ncard:ℝ))≤3*n^2:=by dsimp only[n,L];exact_mod_cast h
 nlinarith only[d,hc,mul_le_mul_of_nonneg_left h' (sq_nonneg r),congrArg (fun x:ℝ=>x^2) rn]
end ErdosFiniteBipShore26

end OMA.R_Erdos128_erdos_128_R4_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R4.H1 := by
  intro V inst deq G tf bad U B dj ui bi big
  classical
  exact OMA.R_Erdos128_erdos_128_R4_H2_R4_H1.ErdosFiniteBipShore26.obstruction G tf bad U B dj ui bi big


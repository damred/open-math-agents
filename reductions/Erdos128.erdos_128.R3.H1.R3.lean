import OMAReductions.R_Erdos128_erdos_128_R3
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # A finite target test for subcubic models of the expanding three-colour branch

Any expanded counterexample in @silvermpx's merged R3 with a homomorphism
to a triangle-free graph of maximum degree three has a model on at most 25
vertices. Sum expansion over the nonempty target fibres: each contributes the
positive additive term, while each source vertex can be counted in at most
three target neighbourhoods. Restricting to the occupied labels preserves all
the graph-model requirements. The residual has no subcubic model of any order.
Credit: @damred.
-/
namespace CubicFibres
open Finset
/-- Each occupied fibre uses one expansion inequality, whereas each source
vertex can be counted in at most three of the target neighbourhoods. -/
theorem occupy {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (J : SimpleGraph W) (f : G →g J)
    (deg : ∀ i, (J.neighborSet i).ncard ≤ 3)
    (expands : ∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) :
    (univ.image f).card ≤ 25 := by
  classical
  let D : Finset W := univ.image f
  let F (i : W) : Finset V := univ.filter (fun v => f v = i)
  let B (i : W) : Finset V := univ.filter (fun v => J.Adj i (f v))
  change D.card ≤ 25
  by_contra hn
  have hD : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0,hi0⟩ := (show D.Nonempty from hD)
  obtain ⟨v0,_,_⟩ := Finset.mem_image.mp hi0
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
  have lin (i : W) (hi : i ∈ D) :
      23 * (F i).card + 2 * Fintype.card V < 25 * (B i).card := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
    have ne : (F i).Nonempty := ⟨v, by simp [F, hv]⟩
    have ind : G.IsIndepSet (F i : Set V) := by
      intro a ha b hb _ hab
      have ha' : f a = i := by simpa [F] using ha
      have hb' : f b = i := by simpa [F] using hb
      have := f.map_adj hab
      simp [ha',hb'] at this
    have sub : {x : V | ∃ y ∈ F i, G.Adj y x} ⊆ (B i : Set V) := by
      rintro x ⟨y,hy,hxy⟩
      have hy' : f y = i := (Finset.mem_filter.mp hy).2
      simpa [B,← hy'] using f.map_adj hxy
    have hc := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hc
    exact (expands _ ne ind).trans_le (Nat.mul_le_mul_left 25 hc)
  have fsum : ∑ i ∈ D, (F i).card = Fintype.card V := by
    simpa [F,D] using (Finset.card_eq_sum_card_image (f := (f : V → W)) (s := (univ : Finset V))).symm
  have bsum : ∑ i ∈ D, (B i).card ≤ 3 * Fintype.card V := by
    calc
      _ = ∑ v : V, (D.filter (fun i => J.Adj i (f v))).card := by
        simp_rw [B,Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _v : V, 3 := Finset.sum_le_sum (fun v _ => by
        have ss : (D.filter (fun i => J.Adj i (f v)) : Set W) ⊆ J.neighborSet (f v) := by
          intro i hi
          exact (Finset.mem_filter.mp hi).2.symm
        have hh := Set.ncard_le_ncard ss (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hh
        exact hh.trans (deg _))
      _ = _ := by simp [Nat.mul_comm]
  have z : 23 * Fintype.card V + D.card * (2 * Fintype.card V) <
      25 * (∑ i ∈ D, (B i).card) := by
    calc
      _ = ∑ i ∈ D, (23 * (F i).card + 2 * Fintype.card V) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, fsum]
        simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      _ < ∑ i ∈ D, 25 * (B i).card := Finset.sum_lt_sum_of_nonempty hD lin
      _ = _ := (Finset.mul_sum ..).symm
  have up := Nat.mul_le_mul_left 25 bsum
  have lim : 26 * (2 * Fintype.card V) ≤ D.card * (2 * Fintype.card V) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Restrict a subcubic model to its occupied vertices. -/
theorem restrict_model {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (J : SimpleGraph W) (f : G →g J)
    (tf : J.CliqueFree 3) (deg : ∀ i, (J.neighborSet i).ncard ≤ 3)
    (small : (univ.image f).card ≤ 25) :
    ∃ (T : Type) (_ : Fintype T) (K : SimpleGraph T),
      Fintype.card T ≤ 25 ∧ K.CliqueFree 3 ∧ (∀ t, (K.neighborSet t).ncard ≤ 3) ∧ Nonempty (G →g K) := by
  classical
  let D : Finset W := univ.image f
  let K := J.induce (D : Set W)
  let g : G →g K := {
    toFun := fun v => ⟨f v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    map_rel' := fun {x y} h => f.map_adj h }
  refine ⟨(D : Set W), inferInstance, K, ?_, ?_, ?_, ⟨g⟩⟩
  · exact (Fintype.card_coe D).le.trans small
  · apply (J.cliqueFree_induce_iff _ _).mpr
    intro t _ ht
    exact tf t ht
  · intro t
    have ss : Subtype.val '' K.neighborSet t ⊆ J.neighborSet t.val := by
      rintro _ ⟨j,hj,rfl⟩
      exact hj
    have hh := Set.ncard_le_ncard ss (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hh
    exact hh.trans (deg _)

end CubicFibres

namespace OMA.R_Erdos128_erdos_128_R3_H1_R3
/-- The finite list of subcubic templates, though source graph order is unrestricted. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (J : SimpleGraph W),
    Fintype.card W ≤ 25 → J.CliqueFree 3 → (∀ i, (J.neighborSet i).ncard ≤ 3) →
    Nonempty (G →g J) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The original expanded three-colour hypotheses, but no subcubic model at all. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (¬ (∃ (m : ℕ) (J : SimpleGraph (Fin m)), J.CliqueFree 3 ∧ (∀ i, (J.neighborSet i).ncard ≤ 3) ∧ Nonempty (G →g J))) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H1 := by
  classical
  intro small rest V _ G tri div4 col expan matching robust
  by_cases hm : (∃ (m : ℕ) (J : SimpleGraph (Fin m)), J.CliqueFree 3 ∧ (∀ i, (J.neighborSet i).ncard ≤ 3) ∧ Nonempty (G →g J))
  · obtain ⟨m,J,tf,deg,⟨f⟩⟩ := hm
    have hc := CubicFibres.occupy G J f deg expan
    obtain ⟨W,inst,K,hsize,htri,hdeg,hmap⟩ := CubicFibres.restrict_model G J f tf deg hc
    exact @small V W _ inst G K hsize htri hdeg hmap
  · exact rest V G tri div4 col expan matching robust hm
end OMA.R_Erdos128_erdos_128_R3_H1_R3

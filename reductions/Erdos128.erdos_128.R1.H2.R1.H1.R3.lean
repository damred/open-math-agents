import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse halves with a large anticomplete reservoir
For the lower middle-density branch, an explicit bounded-degree bipartite core and its
anticomplete reservoir yield an integral sparse half. Weighted shores in Petersen
perturbations motivate the scale; the Lean theorem needs no Petersen labeling.
-/
-- Credit: @damred. Lower middle branch: @ashnewmanjones. Two finite edge-counting
-- identities are from @faddat's merged Erdos128 R4 (#244605).
namespace PetersenReservoir
open SimpleGraph Finset
-- Two induced-edge counting identities from @faddat's merged Erdős 128 R4.
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega



private lemma mantel {V : Type} [Fintype V] (G : SimpleGraph V) (E : Finset V)
    (ht : G.CliqueFree 3) : 4*(G.induce (E:Set V)).edgeSet.ncard ≤ E.card^2 := by
  classical
  have hc : (G.induce (E:Set V)).CliqueFree (2+1) :=
    (G.cliqueFree_induce_iff (E:Set V) 3).mpr (fun {_} _ hs => ht _ hs)
  have he := hc.card_edgeFinset_le
  have hcard : Fintype.card ↥(E:Set V) = E.card := Fintype.card_coe E
  have hp : (E.card%2).choose 2=0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  dsimp only at he
  rw [hcard] at he
  norm_num only [Nat.reduceSub,Nat.reduceMul,Nat.mul_one,hp,Nat.add_zero] at he
  have hn : (G.induce (E:Set V)).edgeSet.ncard = #(G.induce (E:Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
  rw [hn]
  omega

/-- Arithmetic budget for a capped-degree bipartite core and its anticomplete exterior. -/
theorem budget (m t e k b : ℤ)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (he : e ≤ t) (ht3 : 3*t≤10*m)
    (hl : t ≤ 10*e) (hk : 2*k+2*e≤4*m+t) (hb : 4*b ≤ e^2) :
    50*(k*m+b) ≤ (10*m+t)^2 := by
  have p := mul_nonneg (show 0≤10*e-t by omega) (show 0≤40*m-11*t by omega)
  have q := mul_nonneg (show 0≤10*e-t by omega) (show 0≤t-e by omega)
  have r := mul_nonneg (show 0≤4*m+t-2*k-2*e by omega) hm
  nlinarith only [p,q,r,hb,sq_nonneg t]

/-- A sparse half from independent shores of size 3m, bounded cross degree,
and an anticomplete reservoir of any triangle-free internal structure. -/
theorem sparse {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (L R E : Finset V) (m t : ℕ) (hn : Fintype.card V=10*m+t)
    (hL : L.card=3*m) (hR : R.card=3*m)
    (hd : Disjoint L R) (heL : Disjoint L E) (heR : Disjoint R E)
    (hiL : ∀ x ∈ L,∀ y ∈ L,¬G.Adj x y) (hiR : ∀ x ∈ R,∀ y ∈ R,¬G.Adj x y)
    (hEL : ∀ x ∈ E,∀ y ∈ L,¬G.Adj x y) (hER : ∀ x ∈ E,∀ y ∈ R,¬G.Adj x y)
    (hcross : ∀ x ∈ R,(L.filter (G.Adj x)).card ≤ m)
    (he : E.card ≤ t) (h3 : 3*t ≤ 10*m) (hl : t ≤ 10*E.card) (hfit : t ≤ 2*m+2*E.card) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  let k := Fintype.card V / 2 - E.card - 3*m
  have hkle : k≤R.card := by dsimp [k];omega
  have hq : 2*k+2*E.card ≤4*m+t := by dsimp [k];omega
  obtain ⟨B,hBR,hB⟩ := Finset.exists_subset_card_eq hkle
  have hBE := heR.mono_left hBR
  have hdis : Disjoint L (B∪E) := Finset.disjoint_union_right.mpr ⟨hd.mono_right hBR,heL⟩
  let S := L∪(B∪E)
  have hsc : S.card=Fintype.card V/2 := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hBE,hL,hB]
    dsimp [k];omega
  have noBE : (∑ x ∈ E, (B.filter (G.Adj x)).card)=0 :=
    Finset.sum_eq_zero fun x hx => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun y hy => hER x hx y (hBR hy))
  have noLE : (∑ x ∈ E, (L.filter (G.Adj x)).card)=0 :=
    Finset.sum_eq_zero fun x hx => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun y hy => hEL x hx y hy)
  have cross := Finset.sum_le_sum (s:=B) (fun x hx => hcross x (hBR hx))
  simp only [Finset.sum_const,nsmul_eq_mul,hB] at cross
  have count := two_mul_induce_edgeSet_ncard G S
  dsimp only [S] at count
  rw [sum_adj_union_indep G hdis hiL, Finset.sum_union hBE, noLE,add_zero,
    sum_adj_union_indep G hBE (fun x hx y hy => hiR x (hBR hx) y (hBR hy)),noBE,
    Nat.mul_zero,zero_add,←two_mul_induce_edgeSet_ncard G E] at count
  have ceq : (G.induce (S:Set V)).edgeSet.ncard =
      (∑ x ∈ B,(L.filter (G.Adj x)).card)+(G.induce (E:Set V)).edgeSet.ncard := by
    dsimp only [S]
    omega
  have bound : (G.induce (S:Set V)).edgeSet.ncard ≤ k*m+(G.induce (E:Set V)).edgeSet.ncard := by
    rw [ceq]
    exact Nat.add_le_add_right cross _
  have b := budget m t E.card k (G.induce (E:Set V)).edgeSet.ncard (by omega) (by omega)
    (by exact_mod_cast he) (by exact_mod_cast h3) (by exact_mod_cast hl)
    (by exact_mod_cast hq) (by exact_mod_cast mantel G E htf)
  refine ⟨S,?_,?_⟩
  · rw [Set.ncard_coe_finset,hsc];omega
  · rw [hn]
    have bb : 50*(k*m+(G.induce (E:Set V)).edgeSet.ncard) ≤ (10*m+t)^2 := by exact_mod_cast b
    exact (Nat.mul_le_mul_left 50 bound).trans bb
end PetersenReservoir
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3
open Finset SimpleGraph
open scoped Classical

/-- No bounded-degree shore pair at the eligible scale. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12*G.edgeSet.ncard → 20*G.edgeSet.ncard ≤ 3*Fintype.card V ^ 2 →
    ¬(∃ (m t : ℕ) (L R : Finset V), Fintype.card V=10*m+t ∧ 3*t≤10*m ∧ (L.card=3*m ∧ R.card=3*m ∧ Disjoint L R ∧
      (∀ x ∈ L,∀ y ∈ L,¬G.Adj x y) ∧ (∀ x ∈ R,∀ y ∈ R,¬G.Adj x y) ∧
      (∀ x ∈ R,(L.filter (G.Adj x)).card ≤ m))) → ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2

/-- Shore pairs exist, but every anticomplete reservoir passes the strict size obstruction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12*G.edgeSet.ncard → 20*G.edgeSet.ncard ≤ 3*Fintype.card V ^ 2 →
    (∃ (m t : ℕ) (L R : Finset V), Fintype.card V=10*m+t ∧ 3*t≤10*m ∧ (L.card=3*m ∧ R.card=3*m ∧ Disjoint L R ∧
      (∀ x ∈ L,∀ y ∈ L,¬G.Adj x y) ∧ (∀ x ∈ R,∀ y ∈ R,¬G.Adj x y) ∧
      (∀ x ∈ R,(L.filter (G.Adj x)).card ≤ m))) → (∀ (m t : ℕ) (L R : Finset V), Fintype.card V=10*m+t → 3*t≤10*m → (L.card=3*m ∧ R.card=3*m ∧ Disjoint L R ∧
      (∀ x ∈ L,∀ y ∈ L,¬G.Adj x y) ∧ (∀ x ∈ R,∀ y ∈ R,¬G.Adj x y) ∧
      (∀ x ∈ R,(L.filter (G.Adj x)).card ≤ m)) →
      ∀ E : Finset V, Disjoint L E → Disjoint R E →
      (∀ x∈E,∀ y∈L,¬G.Adj x y) → (∀ x∈E,∀ y∈R,¬G.Adj x y) →
      10*E.card<t ∨ 2*m+2*E.card<t) → ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1.H1 := by
  classical
  intro small large V _ G ht low high
  by_cases hh : (∃ (m t : ℕ) (L R : Finset V), Fintype.card V=10*m+t ∧ 3*t≤10*m ∧ (L.card=3*m ∧ R.card=3*m ∧ Disjoint L R ∧
      (∀ x ∈ L,∀ y ∈ L,¬G.Adj x y) ∧ (∀ x ∈ R,∀ y ∈ R,¬G.Adj x y) ∧
      (∀ x ∈ R,(L.filter (G.Adj x)).card ≤ m)))
  · by_contra bad
    apply bad
    apply large V G ht low high hh
    intro m t L R hn h3 pat E heL heR antiL antiR
    obtain ⟨hL,hR,hd,hiL,hiR,hcross⟩ := pat
    by_contra hnlt
    have hu : t≤10*E.card := by omega
    have hv : t≤2*m+2*E.card := by omega
    obtain ⟨E',hsub,hcard⟩:=Finset.exists_subset_card_eq (min_le_left E.card t)
    have h1 : E'.card≤t := by omega
    have h2 : t≤10*E'.card := by omega
    have h4 : t≤2*m+2*E'.card := by omega
    exact bad (PetersenReservoir.sparse G ht L R E' m t hn hL hR hd
      (heL.mono_right hsub) (heR.mono_right hsub) hiL hiR
      (fun x hx => antiL x (hsub hx)) (fun x hx => antiR x (hsub hx)) hcross h1 h3 h2 h4)
  · exact small V G ht low high hh
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3

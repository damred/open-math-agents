import OMAReductions.R_Erdos1030_erdos_1030_R1_H2_R2

-- Step Erdos1030.erdos_1030.R1.H2.R2.H1
-- Credit: @damred

open Filter Finset SimpleGraph
open scoped Topology Classical

-- The next three lemmas use the finite counting proof by @Saschadss.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1030.erdos_1030.R2.lean (via LTS Wiki)
private lemma card_lt_pairs {n : ℕ} (S : Finset (Fin n)) :
    2 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 < p.2)).card = S.card * S.card - S.card := by
  let A : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let B : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p => p.2 < p.1)
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩, rfl⟩
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun p hpA hpB => ?_
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    exact lt_asymm h1 h2
  have hunion : A ∪ B = S.offDiag := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
      · exact ⟨h1, h2, ne_of_lt hlt⟩
      · exact ⟨h1, h2, ne_of_gt hgt⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  have hcard : A.card + B.card = S.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : S.offDiag.card = S.card * S.card - S.card := by
    have hdiag_disj : Disjoint S.diag S.offDiag := Finset.disjoint_diag_offDiag S
    have hdiag_un : S.diag ∪ S.offDiag = S ×ˢ S := Finset.diag_union_offDiag S
    have hsum : S.diag.card + S.offDiag.card = S.card * S.card := by
      rw [← Finset.card_union_of_disjoint hdiag_disj, hdiag_un, Finset.card_product]
    have hdc : S.diag.card = S.card := by
      symm
      refine Finset.card_bij (fun x _ => (x, x)) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_diag.mpr ⟨hx, rfl⟩
      · intro x₁ _ x₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        obtain ⟨hp1, hpeq⟩ := Finset.mem_diag.mp hp
        exact ⟨p.1, hp1, Prod.ext rfl hpeq⟩
    omega
  change 2 * A.card = S.card * S.card - S.card
  omega

private lemma card_superset_in_powerset {α : Type*} {E F : Finset α} (hFE : F ⊆ E) :
    (E.powerset.filter (fun c : Finset α => F ⊆ c)).card = 2 ^ (E.card - F.card) := by
  have hbij : (E.powerset.filter (fun c : Finset α => F ⊆ c)).card = (E \ F).powerset.card := by
    refine Finset.card_bij (fun c _ => c \ F) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcE, _⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hcE) Subset.rfl)
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : F ⊆ c₁ := (Finset.mem_filter.mp hc₁).2
      have h2 : F ⊆ c₂ := (Finset.mem_filter.mp hc₂).2
      have h1' : (c₁ \ F) ∪ F = c₁ := Finset.sdiff_union_of_subset h1
      have h2' : (c₂ \ F) ∪ F = c₂ := Finset.sdiff_union_of_subset h2
      rw [← h1', ← h2', heq]
    · intro d hd
      have hdE : d ⊆ E \ F := Finset.mem_powerset.mp hd
      have hdF : Disjoint d F := Finset.disjoint_of_subset_left hdE disjoint_sdiff_self_left
      refine ⟨d ∪ F, ?_, Finset.union_sdiff_cancel_right hdF⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset (hdE.trans Finset.sdiff_subset) hFE),
          Finset.subset_union_right⟩
  rw [hbij, Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr hFE]

/-- Erdős's 1947 probabilistic lower bound: for every `k ≥ 3`, `2 ^ ((k - 2) / 2) < R(k, k)`. -/
private lemma erdos_1947_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    2 ^ ((k - 2) / 2) < SimpleGraph.classicalRamsey k k := by
  let n : ℕ := 2 ^ ((k - 2) / 2)
  apply OMA.R_Erdos1030_erdos_1030_R1.lt_classicalRamsey_of_cliqueFree
  let E : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  let mkG (c : Finset (Fin n × Fin n)) (hc : c ⊆ E) : SimpleGraph (Fin n) :=
    { Adj := fun u v => (u, v) ∈ c ∨ (v, u) ∈ c
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun u h => by
        rcases h with hu | hu <;> exact lt_irrefl u (Finset.mem_filter.mp (hc hu)).2⟩ }
  let edgesIn (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hE_sub : ∀ S : Finset (Fin n), edgesIn S ⊆ E := by
    intro S p hp
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
  let bad : Finset (Finset (Fin n × Fin n)) :=
    E.powerset.filter (fun c =>
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        edgesIn S ⊆ c ∨ Disjoint c (edgesIn S))
  have hbad_lt : bad.card < E.powerset.card := by
    by_cases hkn : k ≤ n
    · let e_k : ℕ := (k * k - k) / 2
      have he_k_eq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (edgesIn S).card = e_k := by
        intro S hS
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have h2 : 2 * (edgesIn S).card = k * k - k := by
          have := card_lt_pairs S
          rw [hSc] at this
          exact this
        dsimp [e_k]
        rw [← h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have hbad_sub : bad ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S =>
            E.powerset.filter (fun c => edgesIn S ⊆ c) ∪
            E.powerset.filter (fun c => Disjoint c (edgesIn S))) := by
        intro c hc
        obtain ⟨hcE, S, hS, hcond⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_biUnion.mpr ⟨S, hS, ?_⟩
        rcases hcond with hsub | hdisj
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcE, hsub⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcE, hdisj⟩)
      have hle_sum : bad.card ≤
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (2 * 2 ^ (E.card - e_k)) := by
        calc
          bad.card ≤ (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S =>
              E.powerset.filter (fun c => edgesIn S ⊆ c) ∪
              E.powerset.filter (fun c => Disjoint c (edgesIn S)))).card := Finset.card_le_card hbad_sub
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                (E.powerset.filter (fun c => edgesIn S ⊆ c) ∪
                  E.powerset.filter (fun c => Disjoint c (edgesIn S))).card := Finset.card_biUnion_le
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (2 * 2 ^ (E.card - e_k)) := by
                apply Finset.sum_le_sum
                intro S hS
                have hred : (E.powerset.filter (fun c => edgesIn S ⊆ c)).card = 2 ^ (E.card - e_k) := by
                  rw [← he_k_eq S hS]
                  convert card_superset_in_powerset (hE_sub S)
                have hblue_eq : E.powerset.filter (fun c => Disjoint c (edgesIn S)) = (E \ edgesIn S).powerset := by
                  ext c
                  simp only [Finset.mem_filter, Finset.mem_powerset]
                  constructor
                  · rintro ⟨hcE, hdisj⟩
                    exact Finset.subset_sdiff.mpr ⟨hcE, hdisj⟩
                  · intro hsub
                    exact ⟨hsub.trans Finset.sdiff_subset,
                      Finset.disjoint_of_subset_left hsub disjoint_sdiff_self_left⟩
                have hblue : (E.powerset.filter (fun c => Disjoint c (edgesIn S))).card = 2 ^ (E.card - e_k) := by
                  rw [hblue_eq, Finset.card_powerset, Finset.card_sdiff,
                    Finset.inter_eq_left.mpr (hE_sub S), he_k_eq S hS]
                have hun := Finset.card_union_le
                  (E.powerset.filter (fun c => edgesIn S ⊆ c))
                  (E.powerset.filter (fun c => Disjoint c (edgesIn S)))
                omega
      have hcard_choose : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hbad_le : bad.card ≤ n.choose k * 2 * 2 ^ (E.card - e_k) := by
        rw [Finset.sum_const, smul_eq_mul, hcard_choose] at hle_sum
        linarith
      have hek_le_E : e_k ≤ E.card := by
        obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
        have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
          Finset.mem_powersetCard.mpr hS
        rw [← he_k_eq S hSmem]
        exact Finset.card_le_card (hE_sub S)
      have hchoose_lt : n.choose k * 2 < 2 ^ e_k := by
        have hch_le : n.choose k ≤ n ^ k := by
          calc
            n.choose k ≤ n.descFactorial k := by
              have hfac := Nat.descFactorial_eq_factorial_mul_choose n k
              have hpos : 1 ≤ k.factorial := Nat.factorial_pos k
              nlinarith
            _ ≤ n ^ k := Nat.descFactorial_le_pow n k
        have hpow_eq : n ^ k * 2 = 2 ^ (k * ((k - 2) / 2) + 1) := by
          dsimp [n]
          rw [← pow_mul, mul_comm ((k - 2) / 2) k, pow_succ]
        have hexp_lt : k * ((k - 2) / 2) + 1 < e_k := by
          dsimp [e_k]
          have hk4 : 4 ≤ k := by
            by_contra hlt4
            have hk3 : k = 3 := by omega
            subst hk3
            norm_num [n] at hkn
          have h2div : 2 * ((k - 2) / 2) ≤ k - 2 := Nat.mul_div_le (k - 2) 2
          have hkk : 2 * (k * ((k - 2) / 2) + 1) ≤ k * (k - 2) + 2 := by
            have : k * (2 * ((k - 2) / 2)) ≤ k * (k - 2) := Nat.mul_le_mul_left k h2div
            linarith
          have hkk2 : k * (k - 2) + 4 ≤ k * k - k := by
            have h1 : k * (k - 2) = k * k - 2 * k := by rw [Nat.mul_sub_left_distrib, mul_comm k 2]
            have h2 : 2 * k ≤ k * k := by nlinarith
            omega
          have hmul : 2 * (k * ((k - 2) / 2) + 2) ≤ k * k - k := by omega
          have hdiv : k * ((k - 2) / 2) + 2 ≤ (k * k - k) / 2 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
          omega
        calc
          n.choose k * 2 ≤ n ^ k * 2 := Nat.mul_le_mul_right 2 hch_le
          _ = 2 ^ (k * ((k - 2) / 2) + 1) := hpow_eq
          _ < 2 ^ e_k := Nat.pow_lt_pow_right (by decide) hexp_lt
      rw [Finset.card_powerset]
      have hpow_split : 2 ^ E.card = 2 ^ e_k * 2 ^ (E.card - e_k) := by
        rw [← pow_add, Nat.add_sub_cancel' hek_le_E]
      rw [hpow_split]
      exact lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right hchoose_lt (by positivity))
    · have hbad_empty : bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        obtain ⟨_, S, hS, _⟩ := Finset.mem_filter.mp hc
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hSle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        omega
      rw [hbad_empty, Finset.card_empty, Finset.card_powerset]
      positivity
  have hnonempty : (E.powerset \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : E.powerset ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hnonempty
  obtain ⟨hcE_mem, hc_not_bad⟩ := Finset.mem_sdiff.mp hc
  have hcE : c ⊆ E := Finset.mem_powerset.mp hcE_mem
  refine ⟨mkG c hcE, ?_, ?_⟩
  · intro S hS
    apply hc_not_bad
    refine Finset.mem_filter.mpr ⟨hcE_mem, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩, Or.inl ?_⟩
    intro p hp
    obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
    have hadj := hS.1 hp1 hp2 (ne_of_lt hlt)
    rcases hadj with h1 | h2
    · exact h1
    · exfalso
      exact lt_asymm hlt (Finset.mem_filter.mp (hcE h2)).2
  · intro S hS
    apply hc_not_bad
    refine Finset.mem_filter.mpr ⟨hcE_mem, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩, Or.inr ?_⟩
    refine Finset.disjoint_left.mpr fun p hpc hpS => ?_
    obtain ⟨hpSS, hlt⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpSS
    have hadj : (mkG c hcE)ᶜ.Adj p.1 p.2 := hS.1 hp1 hp2 (ne_of_lt hlt)
    exact ((mkG c hcE).compl_adj p.1 p.2).mp hadj |>.2 (Or.inl hpc)

/-- On the even subsequence n = 2u + 2, the lower bound gains a factor of
    9/8 at each step relative to the required growth. -/
private lemma diagonal_growth (R : ℕ → ℕ)
    (hR : ∀ k : ℕ, 3 ≤ k → 2 ^ ((k - 2) / 2) < R k) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (4 / 3 : ℝ) ^ n < (R n : ℝ) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * (16 / 9)) (by norm_num : (1 : ℝ) < 9 / 8)
  let u := m + N + 1
  have hu : C * (16 / 9) < (9 / 8 : ℝ) ^ u :=
    hm.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold u; omega))
  refine ⟨2 * u + 2, by unfold u; omega, ?_⟩
  have hl := hR (2 * u + 2) (by unfold u; omega)
  rw [show (2 * u + 2 - 2) / 2 = u by omega] at hl
  calc
    C * (4 / 3 : ℝ) ^ (2 * u + 2) = C * (16 / 9) * (16 / 9) ^ u := by
      rw [pow_add, pow_mul, show (4 / 3 : ℝ) ^ 2 = 16 / 9 by norm_num]
      ring
    _ < (9 / 8 : ℝ) ^ u * (16 / 9) ^ u :=
      mul_lt_mul_of_pos_right hu (pow_pos (by norm_num) u)
    _ = (2 : ℝ) ^ u := by rw [← mul_pow]; norm_num
    _ < (R (2 * u + 2) : ℝ) := by exact_mod_cast hl

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H2_R2.H1 := by
  exact diagonal_growth (fun k => classicalRamsey k k) (fun _ hk => erdos_1947_lower_bound hk)

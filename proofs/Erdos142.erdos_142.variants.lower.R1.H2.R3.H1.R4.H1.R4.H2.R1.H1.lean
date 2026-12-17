import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R4_H2_R1


open Finset

private theorem diff_bound (k N : ℕ) (S : Finset ℕ) (hk : 2 ≤ k) (hn : 2 ≤ N)
    (hs : S ⊆ Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ d ∈ Icc 1 (N - 1),
      S.card * (S.card - 1) ≤ 2 * (N - 1) * (S.filter (fun x => x + d ∈ S)).card ∧
      (∀ x : ℕ, ¬ ∀ i : ℕ, i < k - 1 → x + i * d ∈ S.filter (fun z => z + d ∈ S)) := by
  let D := Icc 1 (N - 1)
  let W (d : ℕ) := S.filter fun x => x + d ∈ S
  let pairs (d : ℕ) := ((W d).image (fun x => (x,x+d))) ∪ ((W d).image (fun x => (x+d,x)))
  have cover : S.offDiag ⊆ D.biUnion pairs := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
    change x ∈ S at hx
    change y ∈ S at hy
    change x ≠ y at hxy
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp (hs hx)
    obtain ⟨hy1,hyN⟩ := mem_Icc.mp (hs hy)
    apply mem_biUnion.mpr
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨y-x, mem_Icc.mpr ⟨by omega,by omega⟩, mem_union_left _ ?_⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by rwa [Nat.add_sub_of_le hlt.le]⟩,
        by simp [Nat.add_sub_of_le hlt.le]⟩
    · refine ⟨x-y, mem_Icc.mpr ⟨by omega,by omega⟩, mem_union_right _ ?_⟩
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rwa [Nat.add_sub_of_le hgt.le]⟩,
        by simp [Nat.add_sub_of_le hgt.le]⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image D (fun j => (W j).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  refine ⟨d,hd,?_,?_⟩
  · have cnt (j : ℕ) (hj : j ∈ D) : (pairs j).card ≤ 2 * (W d).card := by
      rw [two_mul]
      exact (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans (hmax _ hj)) (card_image_le.trans (hmax _ hj)))
    calc
      _ = S.offDiag.card := by rw [offDiag_card, Nat.mul_sub_one]
      _ ≤ _ := (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _j ∈ D, 2 * (W d).card := sum_le_sum cnt
      _ = _ := by simp [D, Nat.card_Icc,W]; ring
  · intro x hall
    have pos : 0 < d := (mem_Icc.mp hd).1
    let f (i : ℕ) := x + i*d
    have inj : Function.Injective f :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel he)
    let T : Set ℕ := (range k : Set ℕ)
    have mem : f '' T ⊆ (S : Set ℕ) := by
      rintro _ ⟨i,hi,rfl⟩
      have hi' := mem_range.mp hi
      cases i with
      | zero => exact (mem_filter.mp (hall 0 (by omega))).1
      | succ i =>
        have h := (mem_filter.mp (hall i (by omega))).2
        simpa [f,Nat.succ_mul,add_assoc] using h
    have he := hf _ mem (by
      refine ⟨x,d,?_,?_⟩
      · rw [← ENat.card_congr (Equiv.Set.image f T inj)]
        simp [T]
      · ext y
        simp [f,T])
    have hn' : k ≤ 1 := by exact_mod_cast he
    omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R4_H2_R1.H1 := by
  intro N S hn hs hf _
  exact diff_bound 4 N S (by decide) (by omega) hs (by simpa using hf)

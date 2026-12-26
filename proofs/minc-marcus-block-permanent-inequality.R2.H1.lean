import OMAReductions.R_minc_marcus_block_permanent_inequality_R2

-- Credit: @damred
-- The mixed terms are a quadratic form in the lower-left block,
-- with matrix the Kronecker product of the first diagonal block
-- and the transpose of the second diagonal block.
open Matrix Finset OMA.S_minc_marcus_block_permanent_inequality
open scoped ComplexOrder Kronecker

private abbrev X := Fin 2 × Fin 2
private abbrev Quad := X × X × X × X

private def listings : List Quad :=
  [((0,0), (0,1), (1,0), (1,1)),
   ((0,0), (0,1), (1,1), (1,0)),
   ((0,0), (1,0), (0,1), (1,1)),
   ((0,0), (1,0), (1,1), (0,1)),
   ((0,0), (1,1), (0,1), (1,0)),
   ((0,0), (1,1), (1,0), (0,1)),
   ((0,1), (0,0), (1,0), (1,1)),
   ((0,1), (0,0), (1,1), (1,0)),
   ((0,1), (1,0), (0,0), (1,1)),
   ((0,1), (1,0), (1,1), (0,0)),
   ((0,1), (1,1), (0,0), (1,0)),
   ((0,1), (1,1), (1,0), (0,0)),
   ((1,0), (0,0), (0,1), (1,1)),
   ((1,0), (0,0), (1,1), (0,1)),
   ((1,0), (0,1), (0,0), (1,1)),
   ((1,0), (0,1), (1,1), (0,0)),
   ((1,0), (1,1), (0,0), (0,1)),
   ((1,0), (1,1), (0,1), (0,0)),
   ((1,1), (0,0), (0,1), (1,0)),
   ((1,1), (0,0), (1,0), (0,1)),
   ((1,1), (0,1), (0,0), (1,0)),
   ((1,1), (0,1), (1,0), (0,0)),
   ((1,1), (1,0), (0,0), (0,1)),
   ((1,1), (1,0), (0,1), (0,0))]

private def images (σ : Equiv.Perm X) : Quad :=
  (σ (0,0), σ (0,1), σ (1,0), σ (1,1))

private lemma images_inj : Function.Injective images := by
  intro σ τ h
  simp only [images, Prod.mk.injEq] at h
  apply Equiv.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private lemma listing_nodup : listings.Nodup := by decide +kernel

set_option maxHeartbeats 2500000 in
private lemma listing_eq : univ.image images = listings.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨σ, _, rfl⟩ := mem_image.mp ht
    have cover : ∀ a b c d : X, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (a,b,c,d) ∈ listings := by
      have casesX : ∀ x : X, x = (0,0) ∨ x = (0,1) ∨ x = (1,0) ∨ x = (1,1) := by
        rintro ⟨i,j⟩
        fin_cases i <;> fin_cases j <;> decide
      intro a b c d hab hac had hbc hbd hcd
      rcases casesX a with rfl | rfl | rfl | rfl <;>
        rcases casesX b with rfl | rfl | rfl | rfl <;>
        try exact (hab rfl).elim
      all_goals
        rcases casesX c with rfl | rfl | rfl | rfl <;>
          first | exact (hac rfl).elim | exact (hbc rfl).elim | skip
      all_goals
        rcases casesX d with rfl | rfl | rfl | rfl <;>
          first | exact (had rfl).elim | exact (hbd rfl).elim | exact (hcd rfl).elim | decide
    apply List.mem_toFinset.mpr
    unfold images
    exact cover _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))
  · rw [card_image_of_injective _ images_inj, card_univ, Fintype.card_perm,
      List.toFinset_card_of_nodup listing_nodup]
    simp only [X, Fintype.card_prod, Fintype.card_fin]
    decide

private noncomputable def summand (A : Matrix X X ℂ) (t : Quad) : ℂ :=
  A t.1 (0,0) * A t.2.1 (0,1) * (A t.2.2.1 (1,0) * A t.2.2.2 (1,1))

private lemma perm_four (A : Matrix X X ℂ) :
    A.permanent = (listings.map (summand A)).sum := by
  rw [← List.sum_toFinset _ listing_nodup, ← listing_eq, sum_image images_inj.injOn,
    Matrix.permanent]
  apply sum_congr rfl
  intro σ _
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, summand, images]

private lemma perm_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.permanent = A 0 0 * A 1 1 + A 1 0 * A 0 1 := by
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, card_pair hn]
    decide
  rw [Matrix.permanent, hu, sum_insert (by simpa using hn), sum_singleton]
  simp [Fin.prod_univ_two]

private def rev2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def lower (A : Matrix X X ℂ) (p : X) : ℂ :=
  A (1, rev2 p.2) (0, rev2 p.1)

private noncomputable def formMat (A : Matrix X X ℂ) : Matrix X X ℂ :=
  block A 0 0 ⊗ₖ (block A 1 1)ᵀ

set_option maxHeartbeats 1800000 in
private lemma perm_split (A : Matrix X X ℂ) (ha : A.IsHermitian) :
    A.permanent = (blockPermanentMatrix A).permanent +
      star (lower A) ⬝ᵥ (formMat A *ᵥ lower A) := by
  have hs : star (lower A) = fun p : X => A (0, rev2 p.1) (1, rev2 p.2) := by
    funext p
    exact ha.apply _ _
  rw [perm_four, hs]
  simp only [perm_two, blockPermanentMatrix, block, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, formMat, kronecker_apply,
    transpose_apply, lower, rev2, if_true, one_ne_zero, if_false,
    listings, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, summand]
  ring

private lemma form_real {n : Type} [Fintype n] {A : Matrix n n ℂ}
    (h : A.IsHermitian) (x : n → ℂ) : 0 = (star x ⬝ᵥ (A *ᵥ x)).im := by
  apply Eq.symm
  apply Complex.conj_eq_iff_im.mp
  change star (star x ⬝ᵥ (A *ᵥ x)) = _
  have hx := Matrix.star_dotProduct x (A *ᵥ x)
  rw [star_mulVec, h.eq, ← dotProduct_mulVec] at hx
  exact hx.symm

private lemma form_nonneg {A : Matrix X X ℂ} (ha : IsHermitianPSD A) :
    (formMat A).PosSemidef := by
  have hp : A.PosSemidef := .of_dotProduct_mulVec_nonneg ha.1 fun x =>
    Complex.nonneg_iff.mpr ⟨ha.2 x, form_real ha.1 x⟩
  have hd (i : Fin 2) : (block A i i).PosSemidef :=
    hp.submatrix (fun j : Fin 2 => (i,j))
  exact (hd 0).kronecker (hd 1).transpose

private lemma form_pos {A : Matrix X X ℂ} (hd : ∀ i, IsHermitianPD (block A i i)) :
    (formMat A).PosDef := by
  have hp (i : Fin 2) : (block A i i).PosDef :=
    .of_dotProduct_mulVec_pos (hd i).1 fun {x} hx =>
      Complex.pos_iff.mpr ⟨(hd i).2 x hx, form_real (hd i).1 x⟩
  exact (hp 0).kronecker (hp 1).transpose

private lemma lower_zero {A : Matrix X X ℂ} (ha : A.IsHermitian) :
    lower A = 0 ↔ ∀ i j : Fin 2, i ≠ j → block A i j = 0 := by
  constructor
  · intro h
    have invol : ∀ i, rev2 (rev2 i) = i := by decide
    have hz (r s : Fin 2) : A (1,r) (0,s) = 0 := by
      simpa only [lower, invol, Pi.zero_apply] using congrFun h (rev2 s, rev2 r)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · ext r s
      change A (0,r) (1,s) = 0
      rw [← ha.apply, hz, star_zero]
    · ext r s
      exact hz r s
    · exact (hij rfl).elim
  · intro h
    funext p
    exact congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B (rev2 p.2) (rev2 p.1))
      (h 1 0 (by decide))

theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R2.H1 := by
  intro A ha
  rw [perm_split A ha.1, Complex.add_re]
  constructor
  · exact le_add_of_nonneg_right
      (Complex.nonneg_iff.mp ((form_nonneg ha).dotProduct_mulVec_nonneg _)).1
  intro hd
  rw [← lower_zero ha.1]
  constructor
  · intro he
    by_contra hn
    have hpos := (Complex.pos_iff.mp ((form_pos hd).dotProduct_mulVec_pos hn)).1
    exact (ne_of_gt (lt_add_of_pos_right _ hpos)) he
  · intro hz
    rw [hz, star_zero, zero_dotProduct, Complex.zero_re, add_zero]

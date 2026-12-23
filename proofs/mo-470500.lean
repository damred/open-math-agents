import OMAStatements.S_mo_470500

-- Credit: @damred
-- The two principal opens are suggested by the discussion of the field case
-- at https://math.stackexchange.com/a/4946901. We use explicit sections and
-- coefficient comparison, with no domain or flatness hypothesis on the base.
open OMA.S_mo_470500 MvPolynomial
open scoped TensorProduct

namespace RowDescent
noncomputable section

section
variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] [Algebra A B]

-- A tensor equalizer element cannot distinguish two evaluations over A.
lemma compareMaps {z : B} (hz : z ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] z)
    (f g : B →+* D) (h : ∀ a, f (algebraMap A B a) = g (algebraMap A B a)) :
    f z = g z := by
  let : Algebra A D := (f.comp (algebraMap A B)).toAlgebra
  let F : B →ₐ[A] D := { f with commutes' := fun _ => rfl }
  let G : B →ₐ[A] D := { g with commutes' := fun a => (h a).symm }
  have e := congrArg (Algebra.TensorProduct.productMap F G) hz
  change F z * G 1 = F 1 * G z at e
  rw [map_one, map_one, mul_one, one_mul] at e
  exact e

-- A section after inverting x gives a polynomial numerator after clearing
-- denominators. The extra exponent t allows for torsion in B.
lemma clearSection (x : A) (s : B →+* Localization.Away x)
    (hs : ∀ a, s (algebraMap A B a) = algebraMap A (Localization.Away x) a)
    {z : B} (hz : z ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] z) :
    ∃ n : ℕ, ∃ p : A, algebraMap A B x ^ n * z = algebraMap A B p := by
  let f := algebraMap A B
  let j := algebraMap B (Localization.Away (f x))
  have hu : IsUnit ((j.comp f) x) := IsLocalization.Away.algebraMap_isUnit (f x)
  let L : Localization.Away x →+* Localization.Away (f x) := IsLocalization.Away.lift x hu
  have he (a : A) : L (algebraMap A (Localization.Away x) a) = j (f a) :=
    IsLocalization.Away.lift_eq x hu a
  have e : j z = L (s z) := compareMaps hz j (L.comp s) fun a => by
    rw [RingHom.comp_apply, hs, he]
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj x (s z)
  have heq : j (f x ^ n * z) = j (f p) := by
    rw [map_mul, map_pow, e, ← he, ← he, ← map_pow, ← map_mul, mul_comm, hp]
  obtain ⟨t, ht⟩ := IsLocalization.Away.exists_of_eq (f x) heq
  refine ⟨t + n, x ^ t * p, ?_⟩
  rw [map_mul, map_pow, pow_add, mul_assoc]
  exact ht

end

variable {k : Type*} [CommRing k]

-- The monomial shift in the second coordinate leaves the first exponent
-- unchanged. This works over rings with zero divisors.
lemma separate (n m : ℕ) (p q : A2 k)
    (h : p * X 1 ^ m = q * X 0 ^ n) : X 0 ^ n ∣ p := by
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]
  apply MvPolynomial.ext
  intro d
  rw [coeff_zero]
  by_cases hd : Finsupp.single (0 : Fin 2) n ≤ d
  · exact coeff_modMonomial_of_le p hd
  rw [coeff_modMonomial_of_not_le p hd]
  rw [X_pow_eq_monomial, X_pow_eq_monomial] at h
  have e := congrArg (coeff (d + Finsupp.single (1 : Fin 2) m)) h
  rw [coeff_mul_monomial, mul_one, coeff_mul_monomial', if_neg] at e
  · exact e
  · simpa [Finsupp.single_le_iff] using hd

-- Giving a second row with determinant one defines an evaluation on SL₂.
lemma completeRow {D : Type*} [CommRing D] (j : A2 k →+* D) (c d : D)
    (det : j (X 0) * d - j (X 1) * c = 1) :
    ∃ s : SL2 k →+* D, ∀ a, s (firstRow k a) = j a := by
  let : Algebra k D := (j.comp (algebraMap k (A2 k))).toAlgebra
  let J : A2 k →ₐ[k] D := { j with commutes' := fun _ => rfl }
  let v : Fin 4 → D := ![j (X 0), j (X 1), c, d]
  let I := Ideal.span {(X 0 * X 3 - X 1 * X 2 - 1 : MvPolynomial (Fin 4) k)}
  have hI : I ≤ RingHom.ker (aeval v : MvPolynomial (Fin 4) k →ₐ[k] D).toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    simp only [map_sub, map_mul, map_one, aeval_X]
    exact sub_eq_zero.mpr det
  let S : SL2 k →ₐ[k] D := Ideal.Quotient.liftₐ I (aeval v) fun a ha => hI ha
  have E : S.comp (firstRow k) = J := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, firstRow, aeval_X]
    change (aeval v : MvPolynomial (Fin 4) k →ₐ[k] D) (X ⟨i.val, by omega⟩) = j (X i)
    rw [aeval_X]
    fin_cases i <;> rfl
  exact ⟨S.toRingHom, fun a => DFunLike.congr_fun E a⟩

lemma coprimeRow (k : Type*) [CommRing k] :
    IsCoprime (firstRow k (X 0)) (firstRow k (X 1)) := by
  let I := Ideal.span {(X 0 * X 3 - X 1 * X 2 - 1 : MvPolynomial (Fin 4) k)}
  let Q := Ideal.Quotient.mk I
  have e : Q (X 0 * X 3 - X 1 * X 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub, map_sub, map_mul, map_mul, map_one, sub_eq_zero] at e
  refine ⟨Q (X 3), -Q (X 2), ?_⟩
  rw [firstRow, aeval_X, aeval_X]
  change Q (X 3) * Q (X 0) + -Q (X 2) * Q (X 1) = 1
  exact (show Q (X 3) * Q (X 0) + -Q (X 2) * Q (X 1) = Q (X 0) * Q (X 3) - Q (X 1) * Q (X 2) by ring).trans e

lemma injectiveRow (k : Type*) [CommRing k] : Function.Injective (firstRow k) := by
  let x : A2 k := X 0
  let j := algebraMap (A2 k) (Localization.Away x)
  obtain ⟨s, hs⟩ := completeRow j 0 (IsLocalization.Away.invSelf x) (by
    rw [mul_zero, sub_zero]
    exact IsLocalization.Away.mul_invSelf x)
  intro p q eq
  have E : j p = j q := by rw [← hs, ← hs, eq]
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq x E
  exact (MvPolynomial.isRegular_X_pow n).1 hn

-- On D(x) use the row (0, 1/x), on D(y) use (-1/y, 0).
lemma descend [Algebra (A2 k) (SL2 k)]
    (ha : algebraMap (A2 k) (SL2 k) = (firstRow k).toRingHom)
    (z : SL2 k) (hz : z ⊗ₜ[A2 k] (1 : SL2 k) = (1 : SL2 k) ⊗ₜ[A2 k] z) :
    z ∈ (firstRow k).range := by
  let x : A2 k := X 0
  let y : A2 k := X 1
  let j := algebraMap (A2 k) (Localization.Away x)
  let l := algebraMap (A2 k) (Localization.Away y)
  obtain ⟨s, hs⟩ := completeRow j 0 (IsLocalization.Away.invSelf x) (by
    rw [mul_zero, sub_zero]
    exact IsLocalization.Away.mul_invSelf x)
  obtain ⟨t, ht⟩ := completeRow l (-IsLocalization.Away.invSelf y) 0 (by
    rw [mul_zero, mul_neg, sub_neg_eq_add, zero_add]
    exact IsLocalization.Away.mul_invSelf y)
  obtain ⟨n,p,hp⟩ := clearSection x s (fun a => by rw [ha]; exact hs a) hz
  obtain ⟨m,q,hq⟩ := clearSection y t (fun a => by rw [ha]; exact ht a) hz
  let f := firstRow k
  rw [ha] at hp hq
  change f x ^ n * z = f p at hp
  change f y ^ m * z = f q at hq
  have he : p * y ^ m = q * x ^ n := by
    apply injectiveRow k
    change f _ = f _
    rw [map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    ring
  obtain ⟨r, hr⟩ := separate n m p q he
  change p = x ^ n * r at hr
  have hqr : q = y ^ m * r := by
    apply (show IsRegular (x ^ n) from MvPolynomial.isRegular_X_pow n).1
    calc
      x ^ n * q = q * x ^ n := mul_comm _ _
      _ = x ^ n * (y ^ m * r) := by rw [← he, hr]; ring
  rw [hr, map_mul, map_pow] at hp
  rw [hqr, map_mul, map_pow] at hq
  obtain ⟨u,v,huv⟩ : IsCoprime (f x ^ n) (f y ^ m) := (coprimeRow k).pow
  refine ⟨r, ?_⟩
  change f r = z
  calc
    f r = (u * f x ^ n + v * f y ^ m) * f r := by rw [huv, one_mul]
    _ = (u * f x ^ n + v * f y ^ m) * z := by
      rw [add_mul, mul_assoc, mul_assoc v, ← hp, ← hq, ← mul_assoc, ← mul_assoc, ← add_mul]
    _ = z := by rw [huv, one_mul]

-- Pull back a maximal ideal along evaluation at the origin. Its preimage
-- would contain both entries of a unimodular row.
lemma missesOrigin (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ Function.Surjective (PrimeSpectrum.comap (firstRow k).toRingHom) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal k
  let e : A2 k →ₐ[k] k := aeval fun _ => 0
  let P := PrimeSpectrum.comap e.toRingHom ⟨M, hM.isPrime⟩
  intro sur
  obtain ⟨W, hw⟩ := sur P
  have mem (i : Fin 2) : firstRow k (X i) ∈ W.asIdeal := by
    change X i ∈ (PrimeSpectrum.comap (firstRow k).toRingHom W).asIdeal
    rw [hw]
    change e (X i) ∈ M
    rw [show e (X i) = 0 from aeval_X _ _]
    exact M.zero_mem
  obtain ⟨u,v,h⟩ := coprimeRow k
  apply W.isPrime.one_notMem
  rw [← h]
  exact W.asIdeal.add_mem (W.asIdeal.mul_mem_left u (mem 0)) (W.asIdeal.mul_mem_left v (mem 1))

end
end RowDescent

theorem OMA.solution : type_of% @OMA.S_mo_470500.main := by
  intro k _ _ ha
  have inj := RowDescent.injectiveRow k
  refine ⟨inj, ?_, fun _ => RowDescent.missesOrigin k⟩
  intro C _ _ h he
  let r := h.codRestrict (firstRow k).range (fun c => RowDescent.descend ha (h c) (he c))
  let E := AlgEquiv.ofInjective (firstRow k) inj
  let g := E.symm.toAlgHom.comp r
  have eq : (firstRow k).comp g = h := by
    apply AlgHom.ext
    intro c
    exact congrArg Subtype.val (E.apply_symm_apply (r c))
  refine ⟨g, eq, ?_⟩
  intro g' hg'
  apply AlgHom.ext
  intro c
  exact inj (DFunLike.congr_fun (hg'.trans eq.symm) c)

import OMAStatements.S_mo_61185
import Mathlib.FieldTheory.Perfect

-- Credit: @damred
open OMA.S_mo_61185 Polynomial Filter

noncomputable section
namespace FormalBranches

-- Translation, extension of scalars and inclusion in the power series ring
-- are all injective, so their composite extends to the fraction field.
def translate (n : ℕ) : ℚ[X] →+* R :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.mapRingHom (algebraMap ℚ K)).comp (taylorAlgHom (n : ℚ)).toRingHom)

lemma inj (n : ℕ) : Function.Injective ⇑((algebraMap R L).comp (translate n)) := by
  intro u v h
  have t := IsFractionRing.injective R L h
  apply (taylorEquiv (n : ℚ)).injective
  apply Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  exact Polynomial.coe_injective K t

def into (n : ℕ) : B →+* L := IsFractionRing.lift (inj n)

lemma into_poly (n : ℕ) (u : ℚ[X]) :
    into n (algebraMap ℚ[X] B u) = algebraMap R L (OMA.S_mo_61185.expand n u) :=
  IsFractionRing.lift_algebraMap (inj n) u

-- Only finitely many integer centres can be poles of a given coefficient.
lemma regular (b : B) : ∀ᶠ n : ℕ in atTop, ∃ r : R, algebraMap R L r = into n b := by
  have fin := Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero b)
  obtain ⟨N,hN⟩ := (fin.preimage (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective.injOn).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  have good : b.denom.eval (n : ℚ) ≠ 0 := fun h => hn.not_ge (hN h)
  let d := OMA.S_mo_61185.expand n b.denom
  have hd : PowerSeries.constantCoeff d ≠ 0 := by
    unfold d OMA.S_mo_61185.expand
    rw [Polynomial.constantCoeff_coe, coeff_map, taylor_coeff_zero]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr good
  refine ⟨OMA.S_mo_61185.expand n b.num * d⁻¹, ?_⟩
  have inv : algebraMap R L d⁻¹ * algebraMap R L d = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel d hd, map_one]
  have frac := congrArg (into n) (RatFunc.num_div_denom b)
  rw [map_div₀, into_poly, into_poly] at frac
  rw [← frac, map_mul, div_eq_mul_inv]
  exact congrArg _ (eq_inv_of_mul_eq_one_left inv)

lemma liftPoly (q : B[X]) :
    ∀ᶠ n : ℕ in atTop, ∃ f : R[X], f.map (algebraMap R L) = q.map (into n) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq] with n hp' hq'
    obtain ⟨u,hu⟩ := hp'
    obtain ⟨v,hv⟩ := hq'
    exact ⟨u+v, by rw [Polynomial.map_add, hu, hv, Polynomial.map_add]⟩
  | monomial k b =>
    filter_upwards [regular b] with n h
    obtain ⟨r,hr⟩ := h
    exact ⟨monomial k r, by rw [map_monomial, map_monomial, hr]⟩

-- Lift a Bezout certificate along with the coefficients. This avoids
-- specializing a discriminant and works also for constant polynomials.
lemma models (q : B[X]) (hm : q.Monic) (hs : q.Separable) :
    ∀ᶠ n : ℕ in atTop, ∃ f : R[X], f.map (algebraMap R L) = q.map (into n) ∧
      f.Monic ∧ f.Separable := by
  obtain ⟨a,b,e⟩ := (separable_def' q).mp hs
  filter_upwards [liftPoly q, liftPoly a, liftPoly b] with n hq ha hb
  obtain ⟨f,hf⟩ := hq
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have injR := IsFractionRing.injective R L
  refine ⟨f,hf,?_,?_⟩
  · apply injR
    rw [← leadingCoeff_map_of_injective injR, hf, (hm.map _).leadingCoeff, map_one]
  · refine (separable_def' f).mpr ⟨u,v,?_⟩
    apply Polynomial.map_injective (algebraMap R L) injR
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map,
      hf, hu, hv, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, e, Polynomial.map_one, Polynomial.map_one]

-- Keep track of the residual instead of assuming a root already exists.
-- Taylor's linear term cancels, leaving a multiple of the squared correction.
lemma improve (f : R[X]) (b : R) (m : ℕ)
    (hu : PowerSeries.constantCoeff (f.derivative.eval b) ≠ 0)
    (h : PowerSeries.X ^ m ∣ f.eval b) :
    let b' := b - f.eval b * (f.derivative.eval b)⁻¹
    PowerSeries.X ^ m ∣ b' - b ∧ PowerSeries.X ^ (m*2) ∣ f.eval b' := by
  let e := -(f.eval b * (f.derivative.eval b)⁻¹)
  have he : PowerSeries.X ^ m ∣ e := dvd_neg.mpr (dvd_mul_of_dvd_left h _)
  have hc : f.derivative.eval b * e + f.eval b = 0 := by
    unfold e
    rw [mul_neg, mul_left_comm, PowerSeries.mul_inv_cancel _ hu, mul_one, neg_add_cancel]
  dsimp only
  rw [sub_eq_add_neg b]
  change PowerSeries.X ^ m ∣ b + e - b ∧ PowerSeries.X ^ (m*2) ∣ f.eval (b + e)
  obtain ⟨c,ht⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add b e
  rw [add_sub_cancel_left, ← ht, add_assoc, hc, add_zero, pow_mul]
  exact ⟨he, dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 2) _⟩

lemma precision (f : R[X]) (hs : (f.map PowerSeries.constantCoeff).Separable)
    (a : K) (ha : (f.map PowerSeries.constantCoeff).IsRoot a) (k : ℕ) :
    PowerSeries.constantCoeff (newton f a k) = a ∧
    PowerSeries.X ^ (2^k) ∣ f.eval (newton f a k) ∧
    IsUnit (f.derivative.eval (newton f a k)) ∧
    PowerSeries.X ^ (2^k) ∣ newton f a (k+1) - newton f a k := by
  have simple : (f.map PowerSeries.constantCoeff).derivative.eval a ≠ 0 := by
    simpa only [eval₂_id] using
      hs.eval₂_derivative_ne_zero (RingHom.id K) (x := a) (by rwa [eval₂_id])
  have unitAt (b : R) (h : PowerSeries.constantCoeff b = a) :
      PowerSeries.constantCoeff (f.derivative.eval b) ≠ 0 := by
    rw [← eval₂_at_apply, h, ← eval_map, ← derivative_map]
    exact simple
  have both (i : ℕ) : PowerSeries.constantCoeff (newton f a i) = a ∧
      PowerSeries.X ^ (2^i) ∣ f.eval (newton f a i) := by
    induction i with
    | zero =>
      rw [newton, pow_zero, pow_one, PowerSeries.X_dvd_iff, ← eval₂_at_apply,
        PowerSeries.constantCoeff_C, ← eval_map]
      exact ⟨rfl,ha⟩
    | succ i ih =>
      have step := improve f _ _ (unitAt _ ih.1) ih.2
      have diff : PowerSeries.X ^ (2^i) ∣ newton f a (i+1) - newton f a i := step.1
      have hc := PowerSeries.X_dvd_iff.mp
        ((dvd_pow_self _ (by positivity : 2^i ≠ (0 : ℕ))).trans diff)
      rw [map_sub, ih.1, sub_eq_zero] at hc
      rw [pow_succ]
      exact ⟨hc,step.2⟩
  obtain ⟨hc,hr⟩ := both k
  have hu := unitAt _ hc
  exact ⟨hc,hr,PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu),
    (improve f _ _ hu hr).1⟩

-- Extract a formal limit diagonally. For coefficient i it suffices to
-- read iterate i, since i is strictly less than 2^i even at i = 0.
lemma diagonal (z : ℕ → R)
    (hz : ∀ i : ℕ, PowerSeries.X ^ (2^i) ∣ z (i+1) - z i) :
    ∃ y : R, ∀ k : ℕ, PowerSeries.X ^ (2^k) ∣ y - z k := by
  have stable (i k l : ℕ) (hi : i < 2^k) (hkl : k ≤ l) :
      PowerSeries.coeff i (z l) = PowerSeries.coeff i (z k) := by
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hkl ih =>
      have bound := hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
      have hd := PowerSeries.X_pow_dvd_iff.mp (hz l) i bound
      rw [map_sub, sub_eq_zero] at hd
      exact hd.trans ih
  refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff i (z i)), fun k =>
    PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_⟩
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  rcases le_total k i with h | h
  · exact stable i k i hi h
  · exact (stable i i k Nat.lt_two_pow_self h).symm

lemma branch (f : R[X]) (hs : (f.map PowerSeries.constantCoeff).Separable)
    (a : K) (ha : (f.map PowerSeries.constantCoeff).IsRoot a) :
    ∃ y : R, f.IsRoot y ∧ PowerSeries.constantCoeff y = a ∧
      ∀ k : ℕ, IsUnit (f.derivative.eval (newton f a k)) ∧
        PowerSeries.X ^ (2^k) ∣ y - newton f a k := by
  have h := precision f hs a ha
  obtain ⟨y,hy⟩ := diagonal (newton f a) (fun i => (h i).2.2.2)
  refine ⟨y, ?_, ?_, fun k => ⟨(h k).2.2.1, hy k⟩⟩
  · change f.eval y = 0
    apply PowerSeries.ext
    intro i
    have d := (hy i).trans (Polynomial.sub_dvd_eval_sub y (newton f a i) f)
    have e := dvd_add d (h i).2.1
    rw [sub_add_cancel] at e
    rw [map_zero]
    exact PowerSeries.X_pow_dvd_iff.mp e i Nat.lt_two_pow_self
  · have hh := hy 0
    rw [pow_zero, pow_one, PowerSeries.X_dvd_iff, map_sub, (h 0).1, sub_eq_zero] at hh
    exact hh

end FormalBranches
end

open FormalBranches

theorem OMA.solution : type_of% @OMA.S_mo_61185.main := by
  classical
  intro p hp
  obtain ⟨s,m,hs,hsp,hps⟩ := exists_squarefree_dvd_pow_of_ne_zero hp
  let q := normalize s
  have hm : q.Monic := monic_normalize hs.ne_zero
  have hsep : q.Separable := PerfectField.separable_iff_squarefree.mpr
    ((normalize_associated s).squarefree_iff.mpr hs)
  have hdiv : s ∣ q := dvd_normalize_iff.mpr (dvd_refl _)
  refine ⟨q,hm,hsep,normalize_dvd_iff.mpr hsp,⟨m,hps.trans (pow_dvd_pow_of_dvd hdiv m)⟩,?_⟩
  filter_upwards [models q hm hsep] with n hn
  obtain ⟨f,hf,hmon,hse⟩ := hn
  have hs₀ : (f.map PowerSeries.constantCoeff).Separable := hse.map
  refine ⟨into n,f,into_poly n,hf,hmon,hs₀,?_,branch f hs₀⟩
  calc
    _ = (f.map PowerSeries.constantCoeff).natDegree :=
      splits_iff_card_roots.mp (IsAlgClosed.splits _)
    _ = f.natDegree := hmon.natDegree_map _
    _ = (f.map (algebraMap R L)).natDegree := (hmon.natDegree_map _).symm
    _ = q.natDegree := by rw [hf, hm.natDegree_map]

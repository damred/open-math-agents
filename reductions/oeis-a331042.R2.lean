import OMAStatements.S_oeis_a331042

/-!
# Dispersion of tangency products at record squared inradii

Credit: @damred. OEIS A331042; conjecture of Hugo Pfoertner.
The tangency change of coordinates, uniqueness of the third coordinate and
rank/positivity observations below adapt merged reduction R1 by @para1lel.

For a record let Q be four times the squared inradius, N the number of triangles,
and K the number of distinct products of the two smaller tangency coordinates.
Ordered ternary factorizations of an integer M inject, with one orientation bit,
into the triangles of squared inradius M. An earlier integer competitor, ternary
divisor growth, and complementary divisor pairing imply N ≤ 258 K³. This
dispersion law applies even to the integral records, independent of the conjecture.

For 2 ≤ K ≤ 4 an explicit integer competitor first bounds Q. The universal
divisor envelope, exact integer witnesses, and the parity-weighted small divisor
spectrum narrow this to Q ≤ 15. A second, larger product supplies a bounded
witness at each candidate Q in that interval. Every representation at its
rational value, including arbitrarily long third sides, is nevertheless counted
by the exact two-dimensional coding. This rules out all nonintegral records
after the first two for K ≤ 4 (the K = 1 case has its own comparison ladder).

The residual statements concern K = 5 and K ≥ 6. For each K the numerator
and reduced denominator range over an explicitly finite rectangle, weighted
by the actual multiplicity and independent of any artificial side cutoff.
-/


open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.sigma Pointwise
open ArithmeticFunction
namespace A331042Certificate

lemma tauProdLe (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

lemma tauPrimePower {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p^n).divisors.card = n+1 := by
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

lemma tauThreePrimePower {p : ℕ} (hp : p.Prime) (n : ℕ) :
    2 * (ζ * σ 0) (p^n) = (n+1)*(n+2) := by
  rw [zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [sigma_zero_apply_prime_pow hp]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

lemma tauThreeGrowth (n : ℕ) :
    n.divisors.card ^ 3 ≤ ((ζ * σ 0) n)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [tauPrimePower hp]
    have ht := tauThreePrimePower hp k
    have h := congrArg (fun x : ℕ => x*x) ht
    nlinarith only [h, Nat.zero_le (k*k*(k+1)^2)]
  | coprime a b _ _ hc ha hb =>
    rw [hc.card_divisors_mul, (isMultiplicative_zeta.mul isMultiplicative_sigma).map_mul_of_coprime hc,
      mul_pow, mul_pow]
    exact Nat.mul_le_mul ha hb

lemma modestDivisor (P : ℕ) (hP : 12 ≤ P) :
    ∃ L M : ℕ, P = L*M ∧ 12 ≤ L ∧ L.divisors.card ≤ 8 ∧ 0 < M := by
  let good := fun n : ℕ => 12 ≤ n ∧ n ∣ P
  have hex : ∃ n, good n := ⟨P,hP,dvd_refl P⟩
  let L := Nat.find hex
  have hL : good L := Nat.find_spec hex
  have hl : 12 ≤ L := hL.1
  obtain ⟨M,hM⟩ := hL.2
  obtain ⟨p,hp,i,hi⟩ := Nat.exists_prime_and_dvd (show L ≠ 1 by omega)
  have hip : 0 < i := by
    by_contra! he
    have h0 : i = 0 := by omega
    rw [h0,mul_zero] at hi
    omega
  have hiL : i < L := by
    rw [hi]
    nlinarith only [hp.two_le, Nat.mul_le_mul_right i hp.two_le, hip]
  have hi12 : i < 12 := by
    by_contra! he
    exact (Nat.find_min hex hiL) ⟨he, dvd_trans ⟨p, by rw [hi,mul_comm]⟩ hL.2⟩
  have hik : i.divisors.card ≤ 4 := by interval_cases i <;> decide
  have hprime : p.divisors.card = 2 := by simpa using tauPrimePower hp 1
  have hmpos : 0 < M := by
    by_contra! he
    have h0 : M = 0 := by omega
    rw [h0,mul_zero] at hM
    omega
  refine ⟨L,M,hM,hl,?_,hmpos⟩
  rw [hi]
  exact (tauProdLe p i).trans (by rw [hprime]; omega)

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate
-- The first four coordinate lemmas are from upstream R1, by @para1lel.
lemma radii {a b : ℕ} (hb : 0 < b) {i j k x y z : ℕ}
    (hi : 0 < i) (hx : x + k = i + j) (hy : y + j = i + k) (hz : z + i = j + k) :
    r2 (i,j,k) = (a : ℚ) / (4*b) ↔ b * (x*y) * z = a * (x+y+z) := by
  have p : i + j + k = x + y + z := by omega
  have h : 0 < x + y + z := by omega
  have e₁ : ((i + j + k : ℕ) : ℚ) - 2*i = z := by
    push_cast; linarith only [show (z : ℚ) + i = j + k by exact_mod_cast hz]
  have e₂ : ((i + j + k : ℕ) : ℚ) - 2*j = y := by
    push_cast; linarith only [show (y : ℚ) + j = i + k by exact_mod_cast hy]
  have e₃ : ((i + j + k : ℕ) : ℚ) - 2*k = x := by
    push_cast; linarith only [show (x : ℚ) + k = i + j by exact_mod_cast hx]
  unfold r2
  dsimp only
  rw [e₁, e₂, e₃, p, div_eq_div_iff (by positivity) (by positivity)]
  have t : (b : ℚ) * (x*y) * z = a * ((x+y+z : ℕ) : ℚ) ↔
      b * (x*y) * z = a * (x+y+z) := by norm_cast
  rw [← t]
  constructor <;> intro he <;> linarith only [he]

lemma triangle_count {a b : ℕ} (hb : 0 < b) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z)) :
    T.ncard = cnt ((a : ℚ) / (4*b)) := by
  refine Set.ncard_congr (fun ⟨x,y,z⟩ _ => ((x+y)/2,(x+z)/2,(y+z)/2)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨_, _, _, _, _, he⟩ := (hT x y z).mp ht
    have ht' := (hT x y z).mp ht
    refine ⟨by unfold IsTri; dsimp only; omega, (radii (x:=x) (y:=y) (z:=z) hb ?_ ?_ ?_ ?_).mpr he⟩ <;> omega
  · rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h h' he
    rw [hT] at h h'
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨i,j,k⟩ ⟨ht,hr⟩
    unfold IsTri at ht
    dsimp only at ht
    refine ⟨(i+j-k,i+k-j,j+k-i), (hT _ _ _).mpr ⟨by omega, by omega, by omega,
      by omega, by omega, (radii hb (by omega) (by omega) (by omega) (by omega)).mp hr⟩, ?_⟩
    simp only [Prod.mk.injEq]
    omega

lemma bounds {a b x y z : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (he : b * (x*y) * z = a * (x+y+z)) :
    a < b * (x*y) ∧ b * (x*y) ≤ 3*a := by
  have zpos : 0 < z := by omega
  constructor
  · exact Nat.lt_of_mul_lt_mul_right (by rw [he]; exact Nat.mul_lt_mul_of_pos_left (by omega) ha :
      a * z < b * (x*y) * z)
  · apply Nat.le_of_mul_le_mul_right _ zpos
    rw [he, show 3*a*z = a*(3*z) by ring]
    exact Nat.mul_le_mul_left _ (by omega)

lemma unique_last {a b x y z w : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (he : b * (x*y) * z = a * (x+y+z))
    (hf : b * (x*y) * w = a * (x+y+w)) : z = w := by
  have hp := (bounds ha hx hy hz he).1
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b * (x*y) - a by omega)
  rw [Nat.sub_mul, Nat.sub_mul, he, hf, mul_add a (x+y), mul_add a (x+y)]
  omega

lemma tangentFinite {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z)) : T.Finite := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1,t.2.1)
  let box := Finset.range (3*a+1) ×ˢ Finset.range (3*a+1)
  apply Set.Finite.of_injOn (f:=f) (t:=(↑box : Set (ℕ × ℕ))) _ _ box.finite_toSet
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _).mp h
    have bnd := (bounds ha hx hy hz he).2
    have hxy : y ≤ x*y := Nat.le_mul_of_pos_left y hx
    have hbxy : x*y ≤ b*(x*y) := Nat.le_mul_of_pos_left _ hb
    simpa [box,f] using (show x < 3*a+1 ∧ y < 3*a+1 by omega)
  · rintro ⟨x,y,z⟩ h ⟨x',y',w⟩ h' eq
    obtain ⟨rfl,rfl⟩ : x = x' ∧ y = y' := Prod.mk.inj eq
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _).mp h
    rw [unique_last ha hx hy hz he ((hT _ _ _).mp h').2.2.2.2.2]

end A331042Certificate

open OMA.S_oeis_a331042
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.sigma
open ArithmeticFunction A331042Certificate
namespace A331042Certificate

lemma constructionIdentity (d e f h M : ℕ) (hh : h=e*f) (hm : M=d*h) :
    (2*d * (2*(h+e))) * (2*(h+f*(h+d))) =
      (4*M) * (2*d + 2*(h+e) + 2*(h+f*(h+d))) := by
  subst M; subst h; ring

/-- All ordered triple factorizations of M give triangles at squared radius M;
an orientation bit recovers the order of the two smaller tangency coordinates. -/
lemma manyTriangles (M : ℕ) (hM : 0 < M) :
    (ζ * σ 0) M ≤ 2 * cnt (M : ℚ) := by
  classical
  let F := M.divisors.sigma (fun h => h.divisors)
  let T : Set (ℕ × ℕ × ℕ) := {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 % 2 = t.2.1 % 2 ∧ t.1 % 2 = t.2.2 % 2 ∧
    1 * (t.1*t.2.1) * t.2.2 = 4*M*(t.1+t.2.1+t.2.2)}
  have ht : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ 1*(x*y)*z = 4*M*(x+y+z) := fun _ _ _ => Iff.rfl
  have ft := tangentFinite (by positivity : 0 < 4*M) Nat.one_pos T ht
  have card := triangle_count Nat.one_pos T ht
  have cm : T.ncard = cnt (M : ℚ) := by simpa using card
  let f : ((_ : ℕ) × ℕ) → Bool × (ℕ × ℕ × ℕ) := fun ⟨h,e⟩ =>
    let d := M/h
    let v := h+e
    let w := h+(h/e)*(h+d)
    if d ≤ v then (true,2*d,2*v,2*w) else (false,2*v,2*d,2*w)
  let g : Bool × (ℕ × ℕ × ℕ) → (_ : ℕ) × ℕ := fun ⟨tag,x,y,_⟩ =>
    let d := (if tag then x else y)/2
    let h := M/d
    ⟨h, (if tag then y else x)/2 - h⟩
  let U := (Set.univ : Set Bool) ×ˢ T
  have maps : ∀ t ∈ (↑F : Set ((_ : ℕ) × ℕ)), f t ∈ U := by
    rintro ⟨h,e⟩ htF
    obtain ⟨hh,he⟩ := Finset.mem_sigma.mp htF
    have hh0 : 0 < h := Nat.pos_of_mem_divisors hh
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have hhM := Nat.dvd_of_mem_divisors hh
    have heh := Nat.dvd_of_mem_divisors he
    let d := M/h
    let u := h/e
    have dh : d*h=M := Nat.div_mul_cancel hhM
    have eu : e*u=h := Nat.mul_div_cancel' heh
    have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hM hhM) hh0
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hh0 heh) he0
    have heh' : e ≤ h := Nat.le_of_dvd hh0 heh
    have v0 := Nat.le_mul_of_pos_left (h+d) hu
    have h₁ : d ≤ h+u*(h+d) := by omega
    have h₂ : h+e ≤ h+u*(h+d) := by omega
    have id := constructionIdentity d e u h M eu.symm dh.symm
    by_cases ord : d ≤ h+e
    · change (if d ≤ h+e then _ else _) ∈ U
      rw [if_pos ord]
      refine ⟨Set.mem_univ _, (ht (2*d) (2*(h+e)) (2*(h+u*(h+d)))).mpr ?_⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega, by simpa only [one_mul] using id⟩
    · change (if d ≤ h+e then _ else _) ∈ U
      rw [if_neg ord]
      refine ⟨Set.mem_univ _, (ht (2*(h+e)) (2*d) (2*(h+u*(h+d)))).mpr ?_⟩
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      simpa only [one_mul, mul_comm (2*d) (2*(h+e)), add_comm (2*d) (2*(h+e))] using id
  have leftInv : ∀ t ∈ (↑F : Set ((_ : ℕ) × ℕ)), g (f t) = t := by
    rintro ⟨h,e⟩ htF
    obtain ⟨hh,_⟩ := Finset.mem_sigma.mp htF
    have hhM := Nat.dvd_of_mem_divisors hh
    have hd : 0 < M/h := Nat.div_pos (Nat.le_of_dvd hM hhM) (Nat.pos_of_mem_divisors hh)
    have dh := Nat.div_mul_cancel hhM
    have recover : M/(M/h) = h := Nat.div_eq_of_eq_mul_right hd dh.symm
    by_cases hle : M/h ≤ h+e <;> simp [f,g,hle,recover]
  have le := Set.ncard_le_ncard_of_injOn f maps (fun x hx y hy eq =>
    (leftInv x hx).symm.trans ((congrArg g eq).trans (leftInv y hy)))
    (Set.finite_univ.prod ft)
  rw [Set.ncard_coe_finset, Set.ncard_prod, cm] at le
  rw [zeta_mul_apply]
  simpa [F,Finset.card_sigma,sigma_zero_apply] using le

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

/-- An entire fixed-product fiber is described without multiplicities by the
smaller divisor of its product. The larger coordinate and the last tangency
coordinate can both be recovered. -/
lemma productCoding {a b : ℕ} (ha : 0 < a) (T : Set (ℕ × ℕ × ℕ)) (ht : T.Finite)
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ b*(x*y)*z=a*(x+y+z)) :
    let S := ht.toFinset.image (fun t => t.1*t.2.1)
    T.ncard ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card := by
  classical
  let S := ht.toFinset.image (fun t => t.1*t.2.1)
  let D := fun p => (Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)
  let F := S.sigma D
  let f : ℕ × ℕ × ℕ → (_ : ℕ) × ℕ := fun t => ⟨t.1*t.2.1,t.1⟩
  have maps : ∀ t ∈ T, f t ∈ (↑F : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,_,_,_,_⟩ := (hT x y z).mp h
    refine Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨(x,y,z),ht.mem_toFinset.mpr h,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,Nat.le_sqrt.mpr (Nat.mul_le_mul_left x hy)⟩,
        dvd_mul_right x y⟩⟩
  have inj : Set.InjOn f T := by
    rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' eq
    have hx : x=u := congrArg Sigma.snd eq
    have ep : x*y=u*v := congrArg Sigma.fst eq
    subst u
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _).mp h
    have ey := Nat.eq_of_mul_eq_mul_left hx ep
    subst v
    rw [unique_last ha hx hy hz he ((hT _ _ _).mp h').2.2.2.2.2]
  have h := Set.ncard_le_ncard_of_injOn f maps inj F.finite_toSet
  simpa only [Set.ncard_coe_finset,F,Finset.card_sigma,S,D] using h

lemma smallFactors_le_tau {p : ℕ} (hp : 0 < p) :
    ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card ≤ p.divisors.card :=
  Finset.card_le_card (fun _ hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hp.ne'⟩)

lemma smallFactors_le_root (p : ℕ) :
    ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card ≤ Nat.sqrt p := by
  simpa using (Finset.card_filter_le (Finset.Icc 1 (Nat.sqrt p)) (fun d => d ∣ p))

end A331042Certificate

open OMA.S_oeis_a331042
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.sigma
open ArithmeticFunction
namespace A331042Certificate

lemma pointwiseBound {q : ℚ} (hr : IsRecord q)
    {P : ℕ} (hP : (P : ℚ) ≤ 12*q) :
    P.divisors.card^3 ≤ 2048 * (cnt q)^2 := by
  by_cases small : P < 12
  · have ht : P.divisors.card ≤ 4 := by interval_cases P <;> decide
    have hp := hr.1
    have := Nat.pow_le_pow_left ht 3
    nlinarith only [this, Nat.pow_le_pow_left hp 2]
  obtain ⟨L,M,hm,hL,hτ,hM⟩ := modestDivisor P (by omega)
  have mL : 12*M ≤ P := by rw [hm]; exact Nat.mul_le_mul_right M hL
  have mq : (M : ℚ) ≤ q := by
    have t : (12 : ℚ)*M ≤ P := by exact_mod_cast mL
    linarith
  have rank : cnt (M:ℚ) ≤ cnt q := by
    rcases lt_or_eq_of_le mq with h|h
    · exact (hr.2 _ h).le
    · rw [h]
  have h1 : P.divisors.card ≤ 8*M.divisors.card := by
    rw [hm]; exact (tauProdLe L M).trans (Nat.mul_le_mul_right _ hτ)
  have hh := tauThreeGrowth M
  have h2 := (manyTriangles M hM).trans (Nat.mul_le_mul_left 2 rank)
  have cube := Nat.pow_le_pow_left h1 3
  have square := Nat.pow_le_pow_left h2 2
  nlinarith only [cube,hh,square]

lemma densityAllRecords {q : ℚ} (hr : IsRecord q)
    (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p ∧ (p : ℚ) ≤ 12*q)
    (hc : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card) :
    cnt q ≤ 2048 * S.card^3 := by
  let D := fun p => ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at hc
    exact Nat.not_lt_of_ge hc hr.1
  obtain ⟨r,hrS,hm⟩ := S.exists_max_image D hne
  have hB : cnt q ≤ S.card * D r := hc.trans (calc
    ∑ p ∈ S, D p ≤ ∑ _p ∈ S, D r := Finset.sum_le_sum hm
    _ = _ := by simp)
  have hR := (Nat.pow_le_pow_left (smallFactors_le_tau (hp r hrS).1) 3).trans
    (pointwiseBound hr (hp r hrS).2)
  have eq : (cnt q)^2 * cnt q ≤ (cnt q)^2 * (2048*S.card^3) := calc
    _ = (cnt q)^3 := by ring
    _ ≤ (S.card*D r)^3 := Nat.pow_le_pow_left hB 3
    _ = S.card^3 * (D r)^3 := mul_pow _ _ _
    _ ≤ S.card^3 * (2048*(cnt q)^2) := Nat.mul_le_mul_left _ hR
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left eq (by positivity [hr.1])

lemma densityBound {q : ℚ} (hr : IsRecord q) (_hn : ¬ ∃ m : ℤ, 4*q=m)
    (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p ∧ (p : ℚ) ≤ 12*q)
    (hc : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card) :
    cnt q ≤ 2048 * S.card^3 :=
  densityAllRecords hr S hp hc

end A331042Certificate

open OMA.S_oeis_a331042
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.sigma
open ArithmeticFunction
namespace A331042Certificate

lemma concreteLower (a k : ℕ) (ha : 0 < a) (L : List (ℕ × ℕ × ℕ)) (hlen : k ≤ L.length)
    (hnodup : L.Nodup)
    (hvalid : (L.all (fun t => decide (0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 % 2 = t.2.1 % 2 ∧ t.1 % 2 = t.2.2 % 2 ∧
      (t.1*t.2.1)*t.2.2 = a*(t.1+t.2.1+t.2.2)))) = true) :
    k ≤ cnt ((a : ℚ)/4) := by
  let T : Set (ℕ × ℕ × ℕ) := {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 % 2 = t.2.1 % 2 ∧ t.1 % 2 = t.2.2 % 2 ∧
    1*(t.1*t.2.1)*t.2.2=a*(t.1+t.2.1+t.2.2)}
  have ht : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ 1*(x*y)*z=a*(x+y+z) := fun _ _ _ => Iff.rfl
  have c : T.ncard=cnt ((a : ℚ)/4) := by simpa using triangle_count Nat.one_pos T ht
  rw [←c]
  have sub : (↑L.toFinset : Set (ℕ × ℕ × ℕ)) ⊆ T := by
    rintro ⟨x,y,z⟩ h
    apply (ht _ _ _).mpr
    have yes := List.all_eq_true.mp hvalid _ (List.mem_toFinset.mp h)
    simpa only [one_mul,decide_eq_true_eq] using yes
  have b := Set.ncard_le_ncard sub (tangentFinite ha Nat.one_pos T ht)
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup hnodup] at b
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses4095 : 570 ≤ cnt ((4095 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,4097,8390655), (1,4099,4197375), (1,4101,2799615), (1,4103,2100735), (1,4105,1681407),
    (1,4107,1401855), (1,4109,1202175), (1,4111,1052415), (1,4113,935935), (1,4115,842751),
    (1,4119,702975), (1,4121,649215), (1,4123,603135), (1,4125,563199), (1,4127,528255),
    (1,4131,470015), (1,4135,423423), (1,4137,403455), (1,4143,353535), (1,4147,326655),
    (1,4151,303615), (1,4155,283647), (1,4159,266175), (1,4165,243711), (1,4167,237055),
    (1,4173,219135), (1,4175,213759), (1,4179,203775), (1,4185,190463), (1,4191,178815),
    (1,4199,165375), (1,4207,153855), (1,4215,143871), (1,4221,137215), (1,4223,135135),
    (1,4225,133119), (1,4235,123903), (1,4239,120575), (1,4251,111615), (1,4255,108927),
    (1,4263,103935), (1,4275,97279), (1,4277,96255), (1,4287,91455), (1,4303,84735),
    (1,4305,83967), (1,4319,78975), (1,4329,75775), (1,4335,73983), (1,4347,70655),
    (1,4351,69615), (1,4355,68607), (1,4375,63999), (1,4383,62335), (1,4407,57855),
    (1,4415,56511), (1,4431,54015), (1,4455,50687), (1,4459,50175), (1,4479,47775),
    (1,4485,47103), (1,4511,44415), (1,4515,44031), (1,4543,41535), (1,4563,39935),
    (1,4575,39039), (1,4599,37375), (1,4607,36855), (1,4615,36351), (1,4641,34815),
    (1,4655,34047), (1,4671,33215), (1,4719,30975), (1,4725,30719), (1,4735,30303),
    (1,4767,29055), (1,4815,27391), (1,4823,27135), (1,4863,25935), (1,4875,25599),
    (1,4927,24255), (1,4935,24063), (1,4991,22815), (1,5005,22527), (1,5031,22015),
    (1,5055,21567), (1,5103,20735), (1,5119,20475), (1,5135,20223), (1,5187,19455),
    (1,5215,19071), (1,5247,18655), (1,5265,18431), (1,5343,17535), (1,5355,17407),
    (1,5375,17199), (1,5439,16575), (1,5535,15743), (1,5551,15615), (1,5631,15015),
    (1,5655,14847), (1,5733,14335), (1,5759,14175), (1,5775,14079), (1,5887,13455),
    (1,5915,13311), (1,5967,13055), (1,6015,12831), (1,6111,12415), (1,6143,12285),
    (1,6175,12159), (1,6279,11775), (1,6335,11583), (1,6399,11375), (1,6435,11263),
    (1,6591,10815), (1,6615,10751), (1,6655,10647), (1,6783,10335), (1,6825,10239),
    (1,6975,9919), (1,7007,9855), (1,7167,9555), (1,7215,9471), (1,7371,9215),
    (1,7423,9135), (1,7455,9087), (1,7679,8775), (1,7735,8703), (1,7839,8575),
    (1,7935,8463), (1,8127,8255), (2,2048,8394750), (2,2050,1680588), (2,2052,934570),
    (2,2054,647640), (2,2058,401700), (2,2070,188552), (2,2080,131166), (2,2100,81978),
    (2,2106,73780), (2,2184,32790), (2,2340,16394), (2,2730,8196), (3,1367,935025),
    (3,1369,468195), (3,1371,312585), (3,1375,188097), (3,1377,156975), (3,1379,134745),
    (3,1383,105105), (3,1385,94731), (3,1391,73185), (3,1393,68055), (3,1395,63609),
    (3,1401,53235), (3,1403,50505), (3,1407,45825), (3,1417,37275), (3,1419,35945),
    (3,1425,32487), (3,1435,28041), (3,1441,25935), (3,1443,25305), (3,1449,23595),
    (3,1455,22113), (3,1473,18655), (3,1479,17745), (3,1491,16185), (3,1495,15729),
    (3,1505,14703), (3,1521,13335), (3,1545,11739), (3,1547,11625), (3,1555,11193),
    (3,1575,10257), (3,1593,9555), (3,1599,9345), (3,1617,8775), (3,1625,8547),
    (3,1631,8385), (3,1635,8281), (3,1707,6825), (3,1729,6495), (3,1743,6305),
    (3,1745,6279), (3,1755,6153), (3,1785,5811), (3,1833,5355), (3,1859,5145),
    (3,1897,4875), (3,1905,4823), (3,1911,4785), (3,1935,4641), (3,1995,4329),
    (3,2049,4095), (3,2067,4025), (3,2121,3835), (3,2145,3759), (3,2163,3705),
    (3,2275,3417), (3,2353,3255), (3,2391,3185), (3,2457,3075), (3,2505,3003),
    (3,2535,2961), (3,2625,2847), (3,2695,2769), (4,1024,4209660), (4,1026,468650),
    (4,1040,65772), (4,1050,41106), (4,1092,16440), (4,1170,8218), (5,821,338247),
    (5,823,169533), (5,825,113295), (5,831,57057), (5,833,49023), (5,837,38311),
    (5,845,26775), (5,847,24921), (5,855,19565), (5,861,16887), (5,871,13797),
    (5,897,9471), (5,903,8853), (5,945,6175), (5,975,5145), (5,1001,4527),
    (5,1025,4095), (5,1053,3703), (5,1071,3497), (5,1183,2673), (5,1231,2457),
    (5,1287,2261), (5,1365,2055), (5,1437,1911), (6,684,313950), (6,686,134940),
    (6,690,63336), (6,696,35490), (6,700,27534), (6,702,24780), (6,708,19110),
    (6,714,15600), (6,728,11010), (6,742,8580), (6,750,7644), (6,780,5502),
    (6,804,4550), (6,810,4368), (6,840,3666), (6,858,3360), (6,910,2748),
    (6,912,2730), (6,966,2340), (6,980,2262), (6,1014,2100), (6,1092,1830),
    (6,1218,1560), (6,1290,1456), (7,587,173745), (7,589,87165), (7,591,58305),
    (7,593,43875), (7,595,35217), (7,597,29445), (7,603,19825), (7,605,17901),
    (7,609,15015), (7,611,13905), (7,615,12129), (7,621,10205), (7,625,9243),
    (7,637,7245), (7,645,6357), (7,657,5395), (7,659,5265), (7,663,5025),
    (7,675,4433), (7,689,3915), (7,705,3471), (7,715,3249), (7,733,2925),
    (7,741,2805), (7,765,2509), (7,807,2145), (7,819,2065), (7,845,1917),
    (7,881,1755), (7,897,1695), (7,945,1547), (7,955,1521), (7,975,1473),
    (7,1029,1365), (7,1053,1325), (7,1105,1251), (8,512,2129400), (8,520,33264),
    (8,546,8310), (9,457,106015), (9,459,53235), (9,463,26845), (9,465,21567),
    (9,469,15535), (9,475,11011), (9,481,8575), (9,483,7995), (9,495,5733),
    (9,507,4515), (9,511,4225), (9,513,4095), (9,525,3471), (9,559,2485),
    (9,571,2275), (9,585,2079), (9,595,1963), (9,637,1615), (9,687,1365),
    (9,715,1267), (9,735,1209), (9,745,1183), (9,819,1035), (9,861,975),
    (10,410,343980), (10,414,38584), (10,416,26838), (10,420,16770), (10,468,3346),
    (10,546,1668), (11,375,52689), (11,377,30555), (11,385,11583), (11,423,3185),
    (11,455,2097), (11,465,1911), (11,567,1105), (11,585,1043), (11,609,975),
    (12,342,161070), (12,348,18200), (12,350,14118), (12,364,5640), (12,390,2814),
    (12,420,1872), (12,546,930), (12,616,780), (13,317,51975), (13,319,26145),
    (13,321,17535), (13,325,10647), (13,327,8925), (13,329,7695), (13,333,6055),
    (13,335,5481), (13,343,4005), (13,345,3759), (13,351,3185), (13,357,2775),
    (13,375,2037), (13,385,1791), (13,397,1575), (13,399,1545), (13,405,1463),
    (13,441,1135), (13,455,1053), (13,479,945), (13,495,889), (13,525,807),
    (13,561,735), (13,567,725), (14,294,60060), (14,300,12246), (14,312,4890),
    (14,390,1212), (15,275,39585), (15,277,19929), (15,279,13377), (15,281,10101),
    (15,285,6825), (15,287,5889), (15,289,5187), (15,291,4641), (15,297,3549),
    (15,299,3297), (15,301,3081), (15,309,2457), (15,315,2145), (15,321,1911),
    (15,325,1785), (15,327,1729), (15,329,1677), (15,345,1365), (15,351,1281),
    (15,357,1209), (15,377,1029), (15,381,1001), (15,385,975), (15,399,897),
    (15,417,819), (15,429,777), (15,441,741), (15,455,705), (15,481,651),
    (15,489,637), (15,507,609), (15,525,585), (16,256,1113840), (16,260,17388),
    (16,364,900), (16,442,630), (17,241,528255), (17,243,29575), (17,245,15327),
    (17,247,10395), (17,255,4641), (17,257,4095), (17,273,2175), (17,315,1079),
    (17,351,805), (17,455,531), (18,228,111930), (18,230,22568), (18,234,8820),
    (18,260,1946), (19,217,34515), (19,225,5551), (19,273,1095), (20,208,14364),
    (20,210,8970), (20,212,6552), (20,228,2184), (20,234,1778), (20,270,910),
    (21,197,21255), (21,199,10725), (21,201,7215), (21,205,4407), (21,207,3705),
    (21,213,2535), (21,215,2301), (21,221,1815), (21,225,1599), (21,231,1365),
    (21,247,1005), (21,249,975), (21,255,897), (21,273,735), (21,285,663),
    (21,303,585), (21,325,519), (21,351,465), (21,357,455), (21,375,429),
    (23,181,12285), (23,189,3445), (23,195,2289), (23,273,555), (23,351,385),
    (24,174,10010), (24,182,3090), (24,210,1014), (24,322,390), (25,165,25935),
    (25,169,6111), (25,171,4459), (25,175,2925), (25,189,1391), (25,195,1155),
    (25,211,819), (25,273,447), (25,329,351), (26,158,57960), (26,160,11718),
    (26,162,6580), (26,168,2910), (26,180,1442), (26,210,708), (27,153,20475),
    (27,155,8281), (27,161,3055), (27,169,1715), (27,175,1313), (27,195,777),
    (27,241,455), (27,273,375), (28,150,6942), (28,156,2760), (28,210,546),
    (28,300,312), (29,143,13545), (30,138,15288), (30,140,6630), (30,150,1820),
    (30,156,1302), (30,168,858), (30,182,636), (30,192,546), (30,266,312),
    (31,133,23985), (31,135,7553), (31,273,285), (32,128,655200), (32,130,10206),
    (33,125,21567), (33,127,6825), (33,129,4095), (33,135,1911), (33,143,1155),
    (33,147,975), (33,175,507), (33,183,455), (33,195,399), (33,255,273),
    (34,144,910), (35,119,9009), (35,121,4563), (35,123,3081), (35,129,1599),
    (35,135,1105), (35,143,801), (35,153,611), (35,155,585), (35,169,459),
    (35,193,351), (35,195,345), (35,231,273), (36,114,68250), (36,130,1162),
    (37,111,50505), (37,117,2695), (38,108,66430), (39,107,7665), (39,109,3885),
    (39,111,2625), (39,113,1995), (39,115,1617), (39,117,1365), (39,119,1185),
    (39,123,945), (39,125,861), (39,129,735), (39,133,645), (39,135,609),
    (39,141,525), (39,145,483), (39,147,465), (39,159,385), (39,161,375),
    (39,165,357), (39,175,321), (39,177,315), (39,189,285), (39,195,273),
    (39,213,245), (39,225,231), (40,104,9072), (40,130,630), (41,105,2847),
    (41,111,1365), (42,98,27300), (42,100,5538), (42,102,3120), (42,104,2190),
    (42,120,702), (42,130,516), (42,144,390), (42,156,330), (43,105,1443)]
  let key := fun t : ℕ × ℕ × ℕ => 8128*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses1440 : 216 ≤ cnt ((1440 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (2,722,260640), (2,724,130680), (2,726,87360), (2,728,65700), (2,730,52704),
    (2,732,44040), (2,736,33210), (2,738,29600), (2,740,26712), (2,744,22380),
    (2,750,18048), (2,756,15160), (2,758,14400), (2,760,13716), (2,768,11550),
    (2,780,9384), (2,792,7940), (2,796,7560), (2,800,7218), (2,810,6496),
    (2,834,5280), (2,840,5052), (2,864,4330), (2,872,4140), (2,900,3608),
    (2,910,3456), (2,948,3000), (2,960,2886), (2,1024,2430), (2,1062,2240),
    (2,1080,2164), (2,1100,2088), (2,1176,1860), (2,1290,1632), (2,1404,1480),
    (2,1440,1442), (4,362,65880), (4,364,33120), (4,366,22200), (4,368,16740),
    (4,370,13464), (4,372,11280), (4,374,9720), (4,376,8550), (4,378,7640),
    (4,380,6912), (4,384,5820), (4,386,5400), (4,388,5040), (4,390,4728),
    (4,396,4000), (4,400,3636), (4,402,3480), (4,408,3090), (4,412,2880),
    (4,416,2700), (4,420,2544), (4,430,2232), (4,432,2180), (4,438,2040),
    (4,440,1998), (4,444,1920), (4,450,1816), (4,464,1620), (4,472,1530),
    (4,480,1452), (4,486,1400), (4,490,1368), (4,500,1296), (4,504,1270),
    (4,516,1200), (4,528,1140), (4,540,1088), (4,542,1080), (4,568,990),
    (4,570,984), (4,594,920), (4,600,906), (4,612,880), (4,620,864),
    (4,640,828), (4,672,780), (4,696,750), (4,720,724), (6,242,29760),
    (6,244,15000), (6,246,10080), (6,248,7620), (6,250,6144), (6,252,5160),
    (6,256,3930), (6,258,3520), (6,260,3192), (6,264,2700), (6,270,2208),
    (6,276,1880), (6,280,1716), (6,288,1470), (6,300,1224), (6,312,1060),
    (6,320,978), (6,322,960), (6,330,896), (6,360,732), (6,384,650),
    (6,404,600), (6,420,568), (6,480,486), (8,182,17100), (8,184,8640),
    (8,186,5820), (8,188,4410), (8,190,3564), (8,192,3000), (8,198,2060),
    (8,200,1872), (8,204,1590), (8,210,1308), (8,216,1120), (8,220,1026),
    (8,240,744), (8,252,650), (8,270,556), (8,274,540), (8,300,462),
    (8,360,368), (10,146,11232), (10,148,5688), (10,150,3840), (10,152,2916),
    (10,156,1992), (10,158,1728), (10,160,1530), (10,162,1376), (10,166,1152),
    (10,168,1068), (10,172,936), (10,180,760), (10,186,672), (10,188,648),
    (10,192,606), (10,200,540), (10,210,480), (10,216,452), (10,228,408),
    (10,232,396), (10,256,342), (10,270,320), (10,276,312), (10,288,298),
    (12,122,8040), (12,124,4080), (12,126,2760), (12,128,2100), (12,130,1704),
    (12,132,1440), (12,136,1110), (12,138,1000), (12,140,912), (12,142,840),
    (12,144,780), (12,150,648), (12,156,560), (12,160,516), (12,164,480),
    (12,168,450), (12,180,384), (12,186,360), (12,192,340), (12,200,318),
    (12,208,300), (12,210,296), (12,230,264), (12,240,252), (14,104,10620),
    (14,108,2440), (14,120,804), (16,92,4860), (16,96,1680), (16,100,1044),
    (16,108,620), (16,120,408), (16,180,196), (18,82,4000), (18,84,2040),
    (18,88,1060), (18,90,864), (18,94,640), (18,96,570), (18,100,472),
    (18,108,360), (18,120,276), (18,136,220), (18,150,192), (18,160,178),
    (20,74,3384), (20,76,1728), (20,78,1176), (20,80,900), (20,84,624),
    (20,88,486), (20,90,440), (20,96,348), (20,108,256), (20,118,216),
    (20,120,210), (20,144,164), (22,66,10560), (22,72,940), (22,108,200),
    (22,126,160), (24,62,2580), (24,64,1320), (24,66,900), (24,68,690),
    (24,70,564)]
  let key := fun t : ℕ × ℕ × ℕ => 1441*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses351 : 76 ≤ cnt ((351 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,353,62127), (1,355,31239), (1,357,20943), (1,359,15795), (1,363,10647),
    (1,367,8073), (1,369,7215), (1,373,5967), (1,375,5499), (1,377,5103),
    (1,387,3783), (1,395,3159), (1,399,2925), (1,403,2727), (1,405,2639),
    (1,417,2223), (1,423,2067), (1,429,1935), (1,439,1755), (1,455,1539),
    (1,459,1495), (1,483,1287), (1,495,1209), (1,507,1143), (1,527,1053),
    (1,549,975), (1,559,945), (1,567,923), (1,585,879), (1,615,819),
    (1,637,783), (1,663,747), (2,176,62478), (2,178,12636), (2,180,7098),
    (2,182,4968), (2,198,1560), (2,208,1134), (2,234,708), (2,282,468),
    (3,119,7137), (3,121,3627), (3,123,2457), (3,127,1521), (3,129,1287),
    (3,135,897), (3,137,819), (3,143,657), (3,147,585), (3,153,507),
    (3,169,387), (3,171,377), (3,177,351), (3,195,297), (3,207,273),
    (3,225,247), (4,88,32292), (4,90,3666), (5,71,6669), (5,81,559),
    (5,89,351), (5,117,183), (6,60,2574), (6,72,338), (6,78,252),
    (6,80,234), (7,51,3393), (7,53,1053), (7,63,273), (7,65,243),
    (7,81,143), (7,93,117), (8,44,18252), (8,52,324), (9,41,975),
    (9,43,507)]
  let key := fun t : ℕ × ℕ × ℕ => 664*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses135 : 64 ≤ cnt ((135 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,137,9315), (1,139,4725), (1,141,3195), (1,145,1971), (1,147,1665),
    (1,153,1155), (1,155,1053), (1,165,747), (1,169,675), (1,171,645),
    (1,189,475), (1,195,441), (1,203,405), (1,225,339), (1,237,315),
    (1,243,305), (2,68,9450), (2,70,1944), (2,72,1110), (2,90,276),
    (3,47,1125), (3,49,585), (3,51,405), (3,53,315), (3,55,261),
    (3,57,225), (3,63,165), (3,65,153), (3,69,135), (3,75,117),
    (3,81,105), (3,85,99), (4,34,5130), (4,36,600), (5,29,459),
    (5,31,243), (5,33,171), (5,35,135), (5,39,99), (5,43,81),
    (5,45,75), (5,51,63), (6,24,450), (6,30,108), (6,32,90),
    (6,36,70), (7,21,315), (7,27,85), (7,39,45), (8,18,390),
    (9,17,195), (9,19,105), (9,21,75), (9,25,51), (9,27,45),
    (9,33,35), (10,14,648), (10,18,84), (11,13,405), (11,15,117),
    (11,21,45), (12,12,360), (12,18,50), (13,15,63)]
  let key := fun t : ℕ × ℕ × ℕ => 244*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses119 : 50 ≤ cnt ((119 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,121,7259), (1,123,3689), (1,125,2499), (1,129,1547), (1,131,1309),
    (1,133,1139), (1,139,833), (1,147,629), (1,149,595), (1,153,539),
    (1,161,459), (1,179,357), (1,187,329), (1,189,323), (1,203,289),
    (1,221,259), (2,60,7378), (2,68,490), (2,70,408), (2,80,238),
    (3,41,1309), (3,45,357), (3,49,221), (3,51,189), (3,61,119),
    (3,77,85), (4,30,4046), (4,32,476), (4,34,266), (4,56,68),
    (5,25,595), (5,31,119), (5,35,85), (5,49,51), (6,20,3094),
    (6,34,56), (7,19,221), (7,21,119), (7,23,85), (7,29,51),
    (9,17,91), (9,21,51), (10,12,2618), (10,14,136), (11,11,1309),
    (11,13,119), (11,17,49), (13,17,35), (14,16,34), (17,19,21)]
  let key := fun t : ℕ × ℕ × ℕ => 222*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses55 : 24 ≤ cnt ((55 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,57,1595), (1,59,825), (1,65,363), (1,69,275), (1,75,209),
    (1,77,195), (1,83,165), (1,99,125), (2,28,1650), (2,30,352),
    (3,19,605), (3,21,165), (3,25,77), (3,29,55), (3,33,45),
    (4,14,990), (5,13,99), (5,15,55), (5,19,33), (6,10,176),
    (6,20,22), (7,11,45), (9,11,25), (11,13,15)]
  let key := fun t : ℕ × ℕ × ℕ => 100*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses32 : 14 ≤ cnt ((32 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (2,18,160), (2,20,88), (2,22,64), (2,24,52), (2,28,40),
    (2,32,34), (4,10,56), (4,12,32), (4,14,24), (4,16,20),
    (6,6,96), (6,8,28), (8,8,16), (8,10,12)]
  let key := fun t : ℕ × ℕ × ℕ => 33*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses35 : 20 ≤ cnt ((35 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,37,665), (1,41,245), (1,45,161), (1,49,125), (1,53,105),
    (1,65,77), (2,18,700), (2,20,154), (2,24,70), (2,28,50),
    (3,15,63), (3,19,35), (4,10,98), (4,14,30), (5,9,49),
    (5,13,21), (6,6,420), (7,7,35), (7,11,15), (8,10,14)]
  let key := fun t : ℕ × ℕ × ℕ => 66*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses495 : 175 ≤ cnt ((495 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,497,123255), (1,499,61875), (1,501,41415), (1,503,31185), (1,505,25047),
    (1,507,20955), (1,513,14135), (1,515,12771), (1,517,11655), (1,519,10725),
    (1,525,8679), (1,531,7315), (1,535,6633), (1,539,6075), (1,555,4587),
    (1,557,4455), (1,561,4215), (1,567,3905), (1,583,3285), (1,585,3223),
    (1,605,2727), (1,615,2541), (1,619,2475), (1,627,2355), (1,675,1859),
    (1,681,1815), (1,693,1735), (1,715,1611), (1,743,1485), (1,759,1425),
    (1,805,1287), (1,825,1239), (1,855,1177), (1,867,1155), (1,891,1115),
    (1,935,1053), (2,248,123750), (2,250,24948), (2,252,13970), (2,264,3990),
    (2,270,2992), (2,330,996), (3,167,14025), (3,169,7095), (3,171,4785),
    (3,175,2937), (3,177,2475), (3,179,2145), (3,183,1705), (3,185,1551),
    (3,187,1425), (3,193,1155), (3,195,1089), (3,201,935), (3,207,825),
    (3,209,795), (3,225,627), (3,231,585), (3,235,561), (3,249,495),
    (3,255,473), (3,275,417), (3,291,385), (3,297,375), (3,305,363),
    (3,319,345), (4,124,63360), (4,126,7150), (4,132,2040), (4,142,990),
    (4,150,726), (4,220,288), (5,101,5247), (5,103,2673), (5,105,1815),
    (5,111,957), (5,117,671), (5,121,567), (5,125,495), (5,135,385),
    (5,143,333), (5,151,297), (5,165,255), (5,177,231), (6,84,4950),
    (6,88,1410), (6,90,1056), (6,110,348), (6,112,330), (6,132,230),
    (7,71,19305), (7,73,2475), (7,75,1353), (7,77,945), (7,81,605),
    (7,95,297), (7,99,265), (7,105,231), (7,129,165), (8,62,34650),
    (8,66,1110), (8,70,594), (8,78,330), (9,57,1815), (9,59,935),
    (9,63,495), (9,65,407), (9,71,275), (9,75,231), (9,77,215),
    (9,87,165), (9,95,143), (9,99,135), (10,50,5940), (10,54,704),
    (10,58,396), (10,60,330), (10,66,228), (10,88,126), (11,47,1305),
    (11,49,675), (11,51,465), (11,55,297), (11,57,255), (11,59,225),
    (11,63,185), (11,65,171), (11,73,135), (11,75,129), (11,81,115),
    (11,87,105), (12,42,2970), (12,44,840), (12,66,130), (13,39,2145),
    (13,45,319), (13,55,153), (14,36,2750), (15,35,825), (15,37,429),
    (15,39,297), (15,41,231), (15,45,165), (15,51,121), (15,55,105),
    (15,57,99), (15,69,77), (17,33,375), (17,39,165), (17,55,81),
    (18,28,2530), (18,30,528), (18,34,220), (18,60,66), (19,27,1265),
    (19,33,195), (21,25,759), (21,31,165), (21,33,135), (21,55,57),
    (22,24,690), (22,30,156), (23,25,297), (23,33,105), (24,44,60),
    (25,27,143), (25,31,99), (25,33,87), (25,45,55), (27,33,75),
    (27,41,55), (30,32,66), (33,33,55), (33,35,51), (33,39,45)]
  let key := fun t : ℕ × ℕ × ℕ => 936*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses63 : 42 ≤ cnt ((63 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,65,2079), (1,67,1071), (1,69,735), (1,71,567), (1,75,399),
    (1,77,351), (1,79,315), (1,81,287), (1,87,231), (1,91,207),
    (1,95,189), (1,99,175), (1,105,159), (1,111,147), (1,119,135),
    (2,32,2142), (2,36,266), (2,42,132), (3,23,273), (3,25,147),
    (3,27,105), (3,33,63), (3,35,57), (3,39,49), (4,16,1260),
    (4,18,154), (5,13,567), (5,15,105), (5,17,63), (5,21,39),
    (6,12,126), (6,14,60), (6,16,42), (7,11,81), (7,13,45),
    (7,15,33), (7,17,27), (7,21,21), (8,8,1008), (9,9,63),
    (9,11,35), (9,15,21)]
  let key := fun t : ℕ × ℕ × ℕ => 120*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses15 : 13 ≤ cnt ((15 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,17,135), (1,19,75), (1,21,55), (1,23,45), (1,25,39),
    (1,27,35), (2,8,150), (2,10,36), (3,7,25), (3,9,15),
    (4,4,120), (5,5,15), (5,7,9)]
  let key := fun t : ℕ × ℕ × ℕ => 28*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses12 : 6 ≤ cnt ((12 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (2,8,30), (2,10,18), (2,12,14), (4,4,24), (4,6,10),
    (6,6,6)]
  let key := fun t : ℕ × ℕ × ℕ => 13*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses7 : 5 ≤ cnt ((7 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,9,35), (1,11,21), (2,4,42), (3,3,21), (3,5,7)]
  let key := fun t : ℕ × ℕ × ℕ => 12*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma witnesses3 : 3 ≤ cnt ((3 : ℚ)/4) := by
  let L : List (ℕ × ℕ × ℕ) := [
    (1,5,9), (2,2,12), (3,3,3)]
  let key := fun t : ℕ × ℕ × ℕ => 6*t.1+t.2.1
  have chain : (L.map key).IsChain (· < ·) := by decide +kernel
  have no : L.Nodup := List.Nodup.of_map key (List.isChain_iff_pairwise.mp chain).nodup
  exact concreteLower _ _ (by decide) L (by decide +kernel) no (by decide +kernel)

lemma tp2_3 : (ζ * σ 0) (2^3) = 10 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 2) 3
  omega

lemma tp2_4 : (ζ * σ 0) (2^4) = 15 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 2) 4
  omega

lemma tp2_5 : (ζ * σ 0) (2^5) = 21 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 2) 5
  omega

lemma tp2_6 : (ζ * σ 0) (2^6) = 28 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 2) 6
  omega

lemma tp3_2 : (ζ * σ 0) (3^2) = 6 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 3) 2
  omega

lemma tp3_3 : (ζ * σ 0) (3^3) = 10 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 3) 3
  omega

lemma tp3_4 : (ζ * σ 0) (3^4) = 15 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 3) 4
  omega

lemma tp5_1 : (ζ * σ 0) (5^1) = 3 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 5) 1
  omega

lemma tp5_2 : (ζ * σ 0) (5^2) = 6 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 5) 2
  omega

lemma tp7_1 : (ζ * σ 0) (7^1) = 3 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 7) 1
  omega

lemma tp11_1 : (ζ * σ 0) (11^1) = 3 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 11) 1
  omega

lemma tp13_1 : (ζ * σ 0) (13^1) = 3 := by
  have h := tauThreePrimePower (by decide : Nat.Prime 13) 1
  omega

lemma combineTau {a b c u v : ℕ} (hc : c=a*b) (hcop : a.Coprime b)
    (ha : (ζ * σ 0) a = u) (hb : (ζ * σ 0) b = v) :
    (ζ * σ 0) c = u*v := by
  rw [hc,(isMultiplicative_zeta.mul isMultiplicative_sigma).map_mul_of_coprime hcop,ha,hb]

lemma value143 : (ζ * σ 0) 143 = 9 :=
  combineTau (by decide) (by decide) tp11_1 tp13_1

lemma value1001 : (ζ * σ 0) 1001 = 27 :=
  combineTau (by decide) (by decide) tp7_1 value143

lemma value25025 : (ζ * σ 0) 25025 = 162 :=
  combineTau (by decide) (by decide) tp5_2 value1001

lemma value2027025 : (ζ * σ 0) 2027025 = 2430 :=
  combineTau (by decide) (by decide) tp3_4 value25025

lemma value129729600 : (ζ * σ 0) 129729600 = 68040 :=
  combineTau (by decide) (by decide) tp2_6 value2027025

lemma lower129729600 : 34020 ≤ cnt (129729600:ℚ) := by
  have h := manyTriangles 129729600 (by decide)
  rw [value129729600] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value35 : (ζ * σ 0) 35 = 9 :=
  combineTau (by decide) (by decide) tp5_1 tp7_1

lemma value945 : (ζ * σ 0) 945 = 90 :=
  combineTau (by decide) (by decide) tp3_3 value35

lemma value15120 : (ζ * σ 0) 15120 = 1350 :=
  combineTau (by decide) (by decide) tp2_4 value945

lemma lower15120 : 675 ≤ cnt (15120:ℚ) := by
  have h := manyTriangles 15120 (by decide)
  rw [value15120] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value5005 : (ζ * σ 0) 5005 = 81 :=
  combineTau (by decide) (by decide) tp5_1 value1001

lemma value135135 : (ζ * σ 0) 135135 = 810 :=
  combineTau (by decide) (by decide) tp3_3 value5005

lemma value2162160 : (ζ * σ 0) 2162160 = 12150 :=
  combineTau (by decide) (by decide) tp2_4 value135135

lemma lower2162160 : 6075 ≤ cnt (2162160:ℚ) := by
  have h := manyTriangles 2162160 (by decide)
  rw [value2162160] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value77 : (ζ * σ 0) 77 = 9 :=
  combineTau (by decide) (by decide) tp7_1 tp11_1

lemma value385 : (ζ * σ 0) 385 = 27 :=
  combineTau (by decide) (by decide) tp5_1 value77

lemma value10395 : (ζ * σ 0) 10395 = 270 :=
  combineTau (by decide) (by decide) tp3_3 value385

lemma value332640 : (ζ * σ 0) 332640 = 5670 :=
  combineTau (by decide) (by decide) tp2_5 value10395

lemma lower332640 : 2835 ≤ cnt (332640:ℚ) := by
  have h := manyTriangles 332640 (by decide)
  rw [value332640] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value175 : (ζ * σ 0) 175 = 18 :=
  combineTau (by decide) (by decide) tp5_2 tp7_1

lemma value1575 : (ζ * σ 0) 1575 = 108 :=
  combineTau (by decide) (by decide) tp3_2 value175

lemma value100800 : (ζ * σ 0) 100800 = 3024 :=
  combineTau (by decide) (by decide) tp2_6 value1575

lemma lower100800 : 1512 ≤ cnt (100800:ℚ) := by
  have h := manyTriangles 100800 (by decide)
  rw [value100800] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value675675 : (ζ * σ 0) 675675 = 1620 :=
  combineTau (by decide) (by decide) tp3_3 value25025

lemma value21621600 : (ζ * σ 0) 21621600 = 34020 :=
  combineTau (by decide) (by decide) tp2_5 value675675

lemma lower21621600 : 17010 ≤ cnt (21621600:ℚ) := by
  have h := manyTriangles 21621600 (by decide)
  rw [value21621600] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value3465 : (ζ * σ 0) 3465 = 162 :=
  combineTau (by decide) (by decide) tp3_2 value385

lemma value221760 : (ζ * σ 0) 221760 = 4536 :=
  combineTau (by decide) (by decide) tp2_6 value3465

lemma lower221760 : 2268 ≤ cnt (221760:ℚ) := by
  have h := manyTriangles 221760 (by decide)
  rw [value221760] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value110880 : (ζ * σ 0) 110880 = 3402 :=
  combineTau (by decide) (by decide) tp2_5 value3465

lemma lower110880 : 1701 ≤ cnt (110880:ℚ) := by
  have h := manyTriangles 110880 (by decide)
  rw [value110880] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value55440 : (ζ * σ 0) 55440 = 2430 :=
  combineTau (by decide) (by decide) tp2_4 value3465

lemma lower55440 : 1215 ≤ cnt (55440:ℚ) := by
  have h := manyTriangles 55440 (by decide)
  rw [value55440] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value2835 : (ζ * σ 0) 2835 = 135 :=
  combineTau (by decide) (by decide) tp3_4 value35

lemma value45360 : (ζ * σ 0) 45360 = 2025 :=
  combineTau (by decide) (by decide) tp2_4 value2835

lemma lower45360 : 1012 ≤ cnt (45360:ℚ) := by
  have h := manyTriangles 45360 (by decide)
  rw [value45360] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value315 : (ζ * σ 0) 315 = 54 :=
  combineTau (by decide) (by decide) tp3_2 value35

lemma value20160 : (ζ * σ 0) 20160 = 1512 :=
  combineTau (by decide) (by decide) tp2_6 value315

lemma lower20160 : 756 ≤ cnt (20160:ℚ) := by
  have h := manyTriangles 20160 (by decide)
  rw [value20160] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value10080 : (ζ * σ 0) 10080 = 1134 :=
  combineTau (by decide) (by decide) tp2_5 value315

lemma lower10080 : 567 ≤ cnt (10080:ℚ) := by
  have h := manyTriangles 10080 (by decide)
  rw [value10080] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value5040 : (ζ * σ 0) 5040 = 810 :=
  combineTau (by decide) (by decide) tp2_4 value315

lemma lower5040 : 405 ≤ cnt (5040:ℚ) := by
  have h := manyTriangles 5040 (by decide)
  rw [value5040] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

lemma value2520 : (ζ * σ 0) 2520 = 540 :=
  combineTau (by decide) (by decide) tp2_3 value315

lemma lower2520 : 270 ≤ cnt (2520:ℚ) := by
  have h := manyTriangles 2520 (by decide)
  rw [value2520] at h
  norm_num only [Nat.cast_ofNat] at h
  omega

end A331042Certificate

open OMA.S_oeis_a331042
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.sigma
open ArithmeticFunction
namespace A331042Certificate

lemma beforeOfBounds {q r : ℚ} (hr : IsRecord q) {c : ℕ} (lower : c ≤ cnt r)
    (upper : cnt q ≤ c) : q ≤ r :=
  le_of_not_gt (fun he => (Nat.not_lt_of_ge (upper.trans lower)) (hr.2 _ he))

lemma sqrtCap {q r : ℚ} (hqr : q ≤ r) {P c : ℕ} (hp : (P:ℚ) ≤ 12*q)
    (hc : 12*r < ((c+1:ℕ):ℚ)^2) : Nat.sqrt P ≤ c := by
  have h : (P:ℚ) < ((c+1:ℕ):ℚ)^2 := by linarith
  have h' : P < (c+1)^2 := by exact_mod_cast h
  exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by simpa [pow_two] using h'))

lemma atLeastTwo {q : ℚ} (hr : IsRecord q) (hn : ¬ ∃ m : ℤ,4*q=m)
    (h3 : 3 ≤ cnt q) (S : Finset ℕ) (hp : ∀ p ∈ S, 0<p ∧ (p:ℚ) ≤ 12*q)
    (hc : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card) :
    2 ≤ S.card := by
  by_contra! h
  have hne : S.Nonempty := by
    by_contra! he
    rw [he,Finset.sum_empty] at hc
    omega
  have hcard : S.card=1 := by have ht := hne.card_pos; omega
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hcard
  have h2048 := densityBound hr hn {p} hp hc
  simp only [Finset.sum_singleton] at hc
  simp only [Finset.card_singleton,one_pow,mul_one] at h2048
  have pq := (hp _ (Finset.mem_singleton_self p)).2
  have root := hc.trans (smallFactors_le_root p)
  have b0 : q ≤ 221760 := beforeOfBounds hr lower221760 (by omega)
  have b1 : q ≤ 110880 := beforeOfBounds hr lower110880
    (root.trans (sqrtCap (c:=1701) b0 pq (by norm_num)))
  have b2 : q ≤ 55440 := beforeOfBounds hr lower55440
    (root.trans (sqrtCap (c:=1215) b1 pq (by norm_num)))
  have b3 : q ≤ 45360 := beforeOfBounds hr lower45360
    (root.trans (sqrtCap (c:=1012) b2 pq (by norm_num)))
  have b4 : q ≤ 20160 := beforeOfBounds hr lower20160
    (root.trans (sqrtCap (c:=756) b3 pq (by norm_num)))
  have b5 : q ≤ 10080 := beforeOfBounds hr lower10080
    (root.trans (sqrtCap (c:=567) b4 pq (by norm_num)))
  have b6 : q ≤ 5040 := beforeOfBounds hr lower5040
    (root.trans (sqrtCap (c:=405) b5 pq (by norm_num)))
  have b7 : q ≤ 2520 := beforeOfBounds hr lower2520
    (root.trans (sqrtCap (c:=270) b6 pq (by norm_num)))
  have b8 : q ≤ 495/4 := beforeOfBounds hr witnesses495
    (root.trans (sqrtCap (c:=175) b7 pq (by norm_num)))
  have b9 : q ≤ 63/4 := beforeOfBounds hr witnesses63
    (root.trans (sqrtCap (c:=42) b8 pq (by norm_num)))
  have b10 : q ≤ 15/4 := beforeOfBounds hr witnesses15
    (root.trans (sqrtCap (c:=13) b9 pq (by norm_num)))
  have b11 : q ≤ 12/4 := beforeOfBounds hr witnesses12
    (root.trans (sqrtCap (c:=6) b10 pq (by norm_num)))
  have p36 : p ≤ 36 := by
    have he : (p:ℚ) ≤ 36 := by linarith only [pq,b11]
    exact_mod_cast he
  have t36 : ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card ≤ 5 := by
    have htable : ∀ i : Fin 37, ((Finset.Icc 1 (Nat.sqrt (i:ℕ))).filter (fun d => d ∣ (i:ℕ))).card ≤ 5 := by decide +kernel
    exact htable ⟨p,by omega⟩
  have b12 : q ≤ 7/4 := beforeOfBounds hr witnesses7 (hc.trans t36)
  have p21 : p ≤ 21 := by
    have he : (p:ℚ) ≤ 21 := by linarith only [pq,b12]
    exact_mod_cast he
  have t21 : ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card ≤ 3 := by
    have htable : ∀ i : Fin 22, ((Finset.Icc 1 (Nat.sqrt (i:ℕ))).filter (fun d => d ∣ (i:ℕ))).card ≤ 3 := by decide +kernel
    exact htable ⟨p,by omega⟩
  have b13 : q ≤ 3/4 := beforeOfBounds hr witnesses3 (hc.trans t21)
  have p9 : p ≤ 9 := by
    have he : (p:ℚ) ≤ 9 := by linarith only [pq,b13]
    exact_mod_cast he
  have t9 : ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p)).card ≤ 2 := by
    have htable : ∀ i : Fin 10, ((Finset.Icc 1 (Nat.sqrt (i:ℕ))).filter (fun d => d ∣ (i:ℕ))).card ≤ 2 := by decide +kernel
    exact htable ⟨p,by omega⟩
  omega

lemma spectrumCutoff {q : ℚ} (hr : IsRecord q) {K : ℕ} (hK : 0 < K)
    (hc : cnt q ≤ 2048 * K^3) : q ≤ (2:ℚ)^(128*K^2) := by
  let n := 128*K^2
  have hM : 0 < (2:ℕ)^n := pow_pos (by decide) _
  have ht := tauThreePrimePower Nat.prime_two n
  have h := manyTriangles (2^n) hM
  have k34 : K^3 ≤ K^4 := Nat.pow_le_pow_right hK (by decide)
  have hnb : 2048*K^3 ≤ cnt ((2^n:ℕ):ℚ) := by
    dsimp only [n] at ht
    nlinarith only [ht,h,k34]
  have hh := beforeOfBounds hr hnb hc
  simpa [n] using hh

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

lemma encodePairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (T : Set (ℕ × ℕ × ℕ)) (ht : T.Finite)
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ b*(x*y)*z=a*(x+y+z)) :
    let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
    T.ncard = (Codes a b).card ∧
      ht.toFinset.image (fun t => t.1*t.2.1) = (Codes a b).image (fun d => d.1*d.2) := by
  classical
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1,t.2.1)
  have recover : ∀ x y z, (x,y,z) ∈ T → z = a*(x+y)/(b*(x*y)-a) := by
    intro x y z h
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _).mp h
    have hlo := (bounds ha hx hy hz he).1
    symm
    apply Nat.div_eq_of_eq_mul_right (Nat.sub_pos_of_lt hlo)
    rw [Nat.sub_mul,he,mul_add a (x+y) z,Nat.add_sub_cancel]
  have maps : ∀ t ∈ T, f t ∈ (↑(Codes a b) : Set (ℕ × ℕ)) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,h₁,h₂,he⟩ := (hT _ _ _).mp h
    have up := (bounds ha hx hy hz he).2
    have hdiv := (Nat.le_div_iff_mul_le hb).mpr (by simpa [mul_comm] using up : (x*y)*b ≤ 3*a)
    have hxy := Nat.le_mul_of_pos_left y hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left x hy).trans hdiv)⟩,
      Finset.mem_Icc.mpr ⟨by dsimp [f];omega, by dsimp [f];omega⟩⟩, ?_⟩
    dsimp only [f]
    rw [←recover _ _ _ h]
    exact (show x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z=a*(x+y+z)
      from ⟨hy,hz,h₁,h₂,he⟩)
  have inj : Set.InjOn f T := by
    rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' eq
    obtain ⟨rfl,rfl⟩ : x=u ∧ y=v := Prod.mk.inj eq
    have hz := (recover _ _ _ h).trans (recover _ _ _ h').symm
    rw [hz]
  have pre : ∀ d ∈ Codes a b, ∃ t ∈ T, f t = d := by
    rintro ⟨x,y⟩ h
    obtain ⟨bbox,hv⟩ := Finset.mem_filter.mp h
    have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp bbox).1).1
    exact ⟨(x,y,_),(hT _ _ _).mpr ⟨hx,hv⟩,rfl⟩
  constructor
  · rw [←Set.ncard_coe_finset]
    exact Set.ncard_congr (fun t _ => f t) maps (fun _ _ h h' eq => inj h h' eq) (fun d hd => by
      obtain ⟨t,ht',eq⟩ := pre d hd; exact ⟨t,ht',eq⟩)
  · ext p
    constructor
    · intro h
      obtain ⟨⟨x,y,z⟩,ht',rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(x,y),maps _ (ht.mem_toFinset.mp ht'),rfl⟩
    · intro h
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨t,ht',rfl⟩ := pre _ hd
      exact Finset.mem_image.mpr ⟨t,ht.mem_toFinset.mpr ht',rfl⟩

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

lemma denominatorPair {a b x y z p M : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hx : 0 < x) (hy : x ≤ y) (hz : y ≤ z) (he : b*(x*y)*z=a*(x+y+z))
    (hsmall : a < b*p) (hdiff : p < x*y) (hcap : x*y ≤ 12*M) :
    b ≤ (12*M+1)^2 := by
  have hdiff' : b*(p+1) ≤ b*(x*y) := Nat.mul_le_mul_left b hdiff
  have hgap : b ≤ b*(x*y)-a := by rw [mul_add,mul_one] at hdiff'; omega
  have hup := (bounds ha hx hy hz he).1
  have hz' : z ≤ (x*y)*(x+y) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc b*z ≤ (b*(x*y)-a)*z := Nat.mul_le_mul_right _ hgap
      _ = a*(x+y) := by rw [Nat.sub_mul,he,mul_add a (x+y) z,Nat.add_sub_cancel]
      _ ≤ (b*(x*y))*(x+y) := Nat.mul_le_mul_right _ hup.le
      _ = _ := by ring
  have xy : x+y ≤ x*y+1 := by
    obtain ⟨u,rfl⟩ : ∃ u, x=u+1 := ⟨x-1,by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, y=v+1 := ⟨y-1,by omega⟩
    nlinarith only [Nat.zero_le (u*v)]
  have bdvd : b ∣ x+y+z := hc.symm.dvd_of_dvd_mul_left ⟨x*y*z,by rw [←he];ring⟩
  calc b ≤ x+y+z := Nat.le_of_dvd (by omega) bdvd
    _ ≤ (x*y+1)*(x+y) := by nlinarith only [hz']
    _ ≤ (12*M+1)*(12*M+1) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma denominatorOfSpectrum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (T : Set (ℕ × ℕ × ℕ)) (ht : T.Finite)
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
      b*(x*y)*z=a*(x+y+z)) {M : ℕ} (hm : a ≤ 4*b*M)
    (hS : 2 ≤ (ht.toFinset.image (fun t => t.1*t.2.1)).card) :
    b ≤ (12*M+1)^2 := by
  let S := ht.toFinset.image (fun t => t.1*t.2.1)
  have h : 1<S.card := hS
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp h
  have aux : ∀ u ∈ S, ∀ v ∈ S, u<v → b ≤ (12*M+1)^2 := by
    intro u hu v hv huv
    obtain ⟨⟨u,w,s⟩,ht',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨x,y,z⟩,ht'',rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hu,hw,hs,_,_,ef⟩ := (hT _ _ _).mp (ht.mem_toFinset.mp ht')
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _).mp (ht.mem_toFinset.mp ht'')
    have bound := (bounds ha hx hy hz he).2
    have cap : x*y ≤ 12*M := by
      apply Nat.le_of_mul_le_mul_left _ hb
      calc b*(x*y) ≤ 3*a := bound
        _ ≤ 3*(4*b*M) := Nat.mul_le_mul_left _ hm
        _ = _ := by ring
    exact denominatorPair ha hb hc hx hy hz he (bounds ha hu hw hs ef).1 huv cap
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux u hu v hv h
  · exact aux v hv u hu h

end A331042Certificate

namespace A331042Certificate

lemma multiplierSplit (p c a b : ℕ) (hp : p.Prime) (hc : a.Coprime b) :
    (if p ∣ a*b then c else 1) = (if p∣a then c else 1) * (if p∣b then c else 1) := by
  by_cases h : p∣a
  · have no : ¬p∣b := by
      intro h'
      have e := Nat.dvd_gcd h h'
      rw [show a.gcd b=1 from hc] at e
      exact hp.not_dvd_one e
    simp [hp.dvd_mul,h,no]
  · simp [hp.dvd_mul,h]

lemma primePowerTest {p u : ℕ} (hp : p.Prime) (hu : u.Prime) (n : ℕ) :
    p ∣ u^(n+1) ↔ p=u := by
  constructor
  · exact fun h => (Nat.prime_dvd_prime_iff_eq hp hu).mp (hp.dvd_of_dvd_pow h)
  · rintro rfl; exact dvd_pow_self _ (by omega)

lemma env2 (e : ℕ) : (e+1)^3 ≤ 8*2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 3
    · interval_cases e <;> decide
    have grow : (e+2)^3 ≤ 2*(e+1)^3 := by
      obtain ⟨k,hk⟩ : ∃ k, e=3+k := ⟨e-3,by omega⟩
      rw [hk]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k)]
    calc (e+1+1)^3 ≤ 2*(e+1)^3 := grow
      _ ≤ 2*(8*2^e) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring
lemma env3 (e : ℕ) : (e+1)^3 ≤ 3*3^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 2
    · interval_cases e <;> decide
    have grow : (e+2)^3 ≤ 3*(e+1)^3 := by
      obtain ⟨k,hk⟩ : ∃ k, e=2+k := ⟨e-2,by omega⟩
      rw [hk]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k)]
    calc (e+1+1)^3 ≤ 3*(e+1)^3 := grow
      _ ≤ 3*(3*3^e) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring
lemma env5 (e : ℕ) : (e+1)^3 ≤ 2*5^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 1
    · interval_cases e <;> decide
    have grow : (e+2)^3 ≤ 5*(e+1)^3 := by
      obtain ⟨k,hk⟩ : ∃ k, e=1+k := ⟨e-1,by omega⟩
      rw [hk]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k)]
    calc (e+1+1)^3 ≤ 5*(e+1)^3 := grow
      _ ≤ 5*(2*5^e) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring
lemma env7 (e : ℕ) : (e+1)^3 ≤ 2*7^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 1
    · interval_cases e <;> decide
    have grow : (e+2)^3 ≤ 7*(e+1)^3 := by
      obtain ⟨k,hk⟩ : ∃ k, e=1+k := ⟨e-1,by omega⟩
      rw [hk]
      nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k)]
    calc (e+1+1)^3 ≤ 7*(e+1)^3 := grow
      _ ≤ 7*(2*7^e) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma tauCubeEnvelope (n : ℕ) : n.divisors.card^3 ≤ 96*n := by
  let B := fun n : ℕ => (if 2∣n then 8 else 1) * (if 3∣n then 3 else 1) *
    (if 5∣n then 2 else 1) * (if 7∣n then 2 else 1)
  have mult : ∀ a b : ℕ, a.Coprime b → B (a*b) = B a * B b := by
    intro a b hc
    simp only [B,multiplierSplit 2 8 a b (by decide) hc,multiplierSplit 3 3 a b (by decide) hc,
      multiplierSplit 5 2 a b (by decide) hc,multiplierSplit 7 2 a b (by decide) hc]
    ring
  have main : ∀ m : ℕ, m.divisors.card^3 ≤ B m * m := by
    intro m
    induction m using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p e hp =>
      rw [tauPrimePower hp]
      cases e with
      | zero => norm_num [B]
      | succ e =>
        simp only [B,primePowerTest (by decide : Nat.Prime 2) hp,
          primePowerTest (by decide : Nat.Prime 3) hp,primePowerTest (by decide : Nat.Prime 5) hp,
          primePowerTest (by decide : Nat.Prime 7) hp]
        by_cases h2 : 2=p
        · subst p; simpa using env2 (e+1)
        by_cases h3 : 3=p
        · subst p; simpa using env3 (e+1)
        by_cases h5 : 5=p
        · subst p; simpa using env5 (e+1)
        by_cases h7 : 7=p
        · subst p; simpa using env7 (e+1)
        simp only [h2,h3,h5,h7,if_false,one_mul]
        have p8 : 8≤p := by
          by_contra! low
          interval_cases p <;> norm_num at *
        have w := Nat.pow_le_pow_left (show e+1 < 2^(e+1) from Nat.lt_two_pow_self) 3
        calc (e+1+1)^3 ≤ (2^(e+1))^3 := w
          _ = 8^(e+1) := by rw [←pow_mul,Nat.mul_comm _ 3,pow_mul]; norm_num
          _ ≤ p^(e+1) := Nat.pow_le_pow_left p8 _
    | coprime a b _ _ hc ha hb =>
      rw [hc.card_divisors_mul,mul_pow,mult a b hc]
      simpa only [mul_mul_mul_comm] using Nat.mul_le_mul ha hb
  have bnd : B n ≤ 96 := by simp only [B];split_ifs <;> decide
  exact (main n).trans (Nat.mul_le_mul_right _ bnd)

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

lemma pairedFactors {p : ℕ} (hp : 0<p) :
    2*((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p)).card ≤ p.divisors.card+1 := by
  classical
  let s := Nat.sqrt p
  let S := (Finset.Icc 1 s).filter (fun d => d∣p)
  let f := fun d => p/d
  let B := S.image f
  have inv : ∀ d ∈ S, f (f d)=d := by
    intro d hd
    obtain ⟨b,div⟩ := Finset.mem_filter.mp hd
    have hd0 := (Finset.mem_Icc.mp b).1
    exact Nat.div_eq_of_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hp div) hd0) (Nat.div_mul_cancel div).symm
  have hcard : B.card=S.card := Finset.card_image_of_injOn (fun x hx y hy eq =>
    (inv _ hx).symm.trans ((congrArg f eq).trans (inv _ hy)))
  have union : S∪B ⊆ p.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hs|hb
    · exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hs).2,hp.ne'⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      exact Nat.mem_divisors.mpr ⟨⟨x, (Nat.div_mul_cancel (Finset.mem_filter.mp hx).2).symm⟩,hp.ne'⟩
  have inter : S∩B ⊆ {s} := by
    intro d hd
    obtain ⟨hs,hb⟩ := Finset.mem_inter.mp hd
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hb
    have dx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have dd := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    have dpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    have xde : d*x=p := by rw [←he];exact Nat.div_mul_cancel (Finset.mem_filter.mp hx).2
    apply Finset.mem_singleton.mpr
    apply eq_of_le_of_not_lt dd
    intro small
    have sq : s*s≤p := Nat.sqrt_le _
    have contra : d*x<p := calc
      d*x ≤ d*s := Nat.mul_le_mul_left _ dx
      _ < s*s := Nat.mul_lt_mul_of_pos_right small (lt_of_lt_of_le dpos dd)
      _ ≤ p := sq
    omega
  have h := Finset.card_union_add_card_inter S B
  have hu := Finset.card_le_card union
  have hi := Finset.card_le_card inter
  rw [Finset.card_singleton] at hi
  change 2*S.card ≤ _
  omega

lemma densitySharp {q : ℚ} (hr : IsRecord q)
    (S : Finset ℕ) (hp : ∀ p ∈ S, 0<p ∧ (p:ℚ)≤12*q)
    (hc : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p)).card) :
    cnt q ≤ 258*S.card^3 := by
  let D := fun p => ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p)).card
  have hne : S.Nonempty := by
    by_contra! he
    rw [he,Finset.sum_empty] at hc
    exact Nat.not_lt_of_ge hc hr.1
  have pos := hne.card_pos
  obtain ⟨p,hpS,hmax⟩ := S.exists_max_image D hne
  have hm : cnt q ≤ S.card*D p := hc.trans (calc
    ∑ r ∈ S, D r ≤ ∑ _r ∈ S,D p := Finset.sum_le_sum hmax
    _ = _ := by simp)
  have hKC : S.card ≤ S.card^3 := by simpa using Nat.pow_le_pow_right pos (show 1≤3 by decide)
  by_cases low : D p ≤ 255
  · exact hm.trans (calc S.card*D p ≤ S.card*255 := Nat.mul_le_mul_left _ low
      _ ≤ S.card^3*258 := Nat.mul_le_mul hKC (by decide)
      _ = _ := mul_comm _ _)
  have ht : 2*D p ≤ p.divisors.card+1 := pairedFactors (hp p hpS).1
  have hd : 511*D p ≤ 256*p.divisors.card := by omega
  have cube := pointwiseBound hr (hp p hpS).2
  have hscaled : 511*cnt q ≤ S.card*(256*p.divisors.card) := calc
    _ ≤ 511*(S.card*D p) := Nat.mul_le_mul_left _ hm
    _ = S.card*(511*D p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd
  have hfinal : (cnt q)^2*(511^3*cnt q) ≤ (cnt q)^2*(511^3*(258*S.card^3)) := calc
    _ = (511*cnt q)^3 := by ring
    _ ≤ (S.card*(256*p.divisors.card))^3 := Nat.pow_le_pow_left hscaled 3
    _ = (S.card^3*256^3)*p.divisors.card^3 := by ring
    _ ≤ (S.card^3*256^3)*(2048*(cnt q)^2) := Nat.mul_le_mul_left _ cube
    _ = ((cnt q)^2*S.card^3)*(256^3*2048) := by ring
    _ ≤ ((cnt q)^2*S.card^3)*(511^3*258) := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring
  have e := Nat.le_of_mul_le_mul_left hfinal (by positivity [hr.1])
  exact Nat.le_of_mul_le_mul_left e (by decide)

end A331042Certificate

namespace A331042Certificate
/-- An entire fixed-product fiber is described without multiplicities by the
smaller divisor of its product. The larger coordinate and the last tangency
coordinate can both be recovered. -/
lemma parityProductCoding {a b : ℕ} (ha : 0 < a) (T : Set (ℕ × ℕ × ℕ)) (ht : T.Finite)
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ b*(x*y)*z=a*(x+y+z)) :
    let S := ht.toFinset.image (fun t => t.1*t.2.1)
    T.ncard ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p ∧ d%2=(p/d)%2)).card := by
  classical
  let S := ht.toFinset.image (fun t => t.1*t.2.1)
  let D := fun p => (Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d ∣ p ∧ d%2=(p/d)%2)
  let F := S.sigma D
  let f : ℕ × ℕ × ℕ → (_ : ℕ) × ℕ := fun t => ⟨t.1*t.2.1,t.1⟩
  have maps : ∀ t ∈ T, f t ∈ (↑F : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,_,hpar,_,_⟩ := (hT x y z).mp h
    refine Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨(x,y,z),ht.mem_toFinset.mpr h,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,Nat.le_sqrt.mpr (Nat.mul_le_mul_left x hy)⟩,
        ⟨dvd_mul_right x y,by
          change x%2 = (x*y / x)%2
          simpa [Nat.mul_div_cancel_left _ hx] using hpar⟩⟩⟩
  have inj : Set.InjOn f T := by
    rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' eq
    have hx : x=u := congrArg Sigma.snd eq
    have ep : x*y=u*v := congrArg Sigma.fst eq
    subst u
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _).mp h
    have ey := Nat.eq_of_mul_eq_mul_left hx ep
    subst v
    rw [unique_last ha hx hy hz he ((hT _ _ _).mp h').2.2.2.2.2]
  have h := Set.ncard_le_ncard_of_injOn f maps inj F.finite_toSet
  simpa only [Set.ncard_coe_finset,F,Finset.card_sigma,S,D] using h


lemma spectrumExcess (S : Finset ℕ) (E : ℕ → ℕ) (b P K n : ℕ)
    (hS : S.card≤K) (hP : ∀ p∈S,p≤P) (hn : n ≤ ∑ p ∈ S,E p) :
    n ≤ K*b + ∑ p ∈ Finset.range (P+1),(E p-b) := by
  have hf : S ⊆ Finset.range (P+1) := fun p hp => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hP _ hp))
  have hh : ∑ p ∈ S, (E p-b) ≤ ∑ p ∈ Finset.range (P+1),(E p-b) :=
    Finset.sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => Nat.zero_le _)
  calc n ≤ ∑ p ∈ S,E p := hn
    _ ≤ ∑ p ∈ S,(b+(E p-b)) := Finset.sum_le_sum (fun p _ => by omega)
    _ = S.card*b+∑ p ∈ S,(E p-b) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hS) hh

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

-- Small radii are checked without a tail cutoff: one witnessed product
-- larger than another forces the larger-product representative into this box.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma tinyBox :
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  ∀ x y : ℕ, 0<x → x≤y → x*y≤45 → x%2=y%2 →
  ∀ z ∈ Finset.Icc y ((x*y-1)*(x+y)), x%2=z%2 →
    let a := x*y*z
    let b := x+y+z
    a % b ≠ 0 → a ≤ 15*b → a < (x*y-1)*b →
    (Codes a b).card ≤ (if 12*b<a then 6 else if 7*b<a then 5 else if 3*b<a then 3 else 2) := by
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  let good := fun (x y : ℕ) => ∀ z ∈ Finset.Icc y ((x*y-1)*(x+y)), x%2=z%2 →
    let a := x*y*z
    let b := x+y+z
    a % b ≠ 0 → a ≤ 15*b → a < (x*y-1)*b →
    (Codes a b).card ≤ (if 12*b<a then 6 else if 7*b<a then 5 else if 3*b<a then 3 else 2)
  change ∀ x y : ℕ, 0<x → x≤y → x*y≤45 → x%2=y%2 → good x y
  intro x y hx hy hxy hpar
  change good x y
  have xcap : x≤6 := calc
    x ≤ Nat.sqrt 45 := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left x hy).trans hxy)
    _ = 6 := by decide +kernel
  by_cases x1 : x=1
  · subst x
    have yc : y=1 ∨ y=3 ∨ y=5 ∨ y=7 ∨ y=9 ∨ y=11 ∨ y=13 ∨ y=15 ∨ y=17 ∨ y=19 ∨ y=21 ∨ y=23 ∨ y=25 ∨ y=27 ∨ y=29 ∨ y=31 ∨ y=33 ∨ y=35 ∨ y=37 ∨ y=39 ∨ y=41 ∨ y=43 ∨ y=45 := by omega
    rcases yc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  by_cases x2 : x=2
  · subst x
    have yc : y=2 ∨ y=4 ∨ y=6 ∨ y=8 ∨ y=10 ∨ y=12 ∨ y=14 ∨ y=16 ∨ y=18 ∨ y=20 ∨ y=22 := by omega
    rcases yc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  by_cases x3 : x=3
  · subst x
    have yc : y=3 ∨ y=5 ∨ y=7 ∨ y=9 ∨ y=11 ∨ y=13 ∨ y=15 := by omega
    rcases yc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  by_cases x4 : x=4
  · subst x
    have yc : y=4 ∨ y=6 ∨ y=8 ∨ y=10 := by omega
    rcases yc with rfl | rfl | rfl | rfl <;> decide +kernel
  by_cases x5 : x=5
  · subst x
    have yc : y=5 ∨ y=7 ∨ y=9 := by omega
    rcases yc with rfl | rfl | rfl <;> decide +kernel
  by_cases x6 : x=6
  · subst x
    have yc : y=6 := by omega
    rcases yc with rfl <;> decide +kernel
  omega

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

lemma nCubeCap {q r : ℚ} (hqr : q ≤ r) {P c : ℕ} (hp : (P:ℚ) ≤ 12*q)
    (bound : 96*(12*r) < ((c+1:ℕ):ℚ)^3) : P.divisors.card ≤ c := by
  have hu := tauCubeEnvelope P
  have eu : ((P.divisors.card:ℕ):ℚ)^3 ≤ 96*P := by exact_mod_cast hu
  by_contra! h
  have h' : c+1 ≤ P.divisors.card := h
  have cmp : ((c+1:ℕ):ℚ)^3 ≤ ((P.divisors.card:ℕ):ℚ)^3 := by exact_mod_cast (Nat.pow_le_pow_left h' 3)
  linarith

lemma fourAreSmall {q : ℚ} (hr : IsRecord q)
    (S : Finset ℕ) (hk : S.card ≤ 4) (hp : ∀ p ∈ S, 0<p ∧ (p:ℚ)≤12*q)
    (hc : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p)).card)
    (he : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter
      (fun d => d∣p ∧ d%2=(p/d)%2)).card) :
    q ≤ 15/4 := by
  let D := fun p => ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p)).card
  let E := fun p => ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p ∧ d%2=(p/d)%2)).card
  have hne : S.Nonempty := by
    by_contra! hempty
    rw [hempty,Finset.sum_empty] at hc
    exact Nat.not_lt_of_ge hc hr.1
  obtain ⟨p,hpS,hmax⟩ := S.exists_max_image D hne
  have hmass : cnt q ≤ 4*D p := hc.trans (calc
    ∑ r ∈ S,D r ≤ ∑ _r ∈ S,D p := Finset.sum_le_sum hmax
    _ = S.card*D p := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hk)
  have pair : 2*D p ≤ p.divisors.card+1 := pairedFactors (hp p hpS).1
  have pq := (hp p hpS).2
  have hN := densitySharp hr S hp hc
  have hbound := Nat.pow_le_pow_left hk 3
  have b0 : q≤21621600 := beforeOfBounds hr lower21621600 (by omega)
  have b1 : q ≤ 2162160 := beforeOfBounds hr lower2162160 (by
    have t := nCubeCap (c:=3036) b0 pq (by norm_num)
    omega)
  have b2 : q ≤ 332640 := beforeOfBounds hr lower332640 (by
    have t := nCubeCap (c:=1416) b1 pq (by norm_num)
    omega)
  have b3 : q ≤ 100800 := beforeOfBounds hr lower100800 (by
    have t := nCubeCap (c:=755) b2 pq (by norm_num)
    omega)
  have b4 : q ≤ 45360 := beforeOfBounds hr lower45360 (by
    have t := nCubeCap (c:=505) b3 pq (by norm_num)
    omega)
  have b5 : q ≤ 20160 := beforeOfBounds hr lower20160 (by
    have t := nCubeCap (c:=377) b4 pq (by norm_num)
    omega)
  have b6 : q ≤ 15120 := beforeOfBounds hr lower15120 (by
    have t := nCubeCap (c:=336) b5 pq (by norm_num)
    omega)
  have b7 : q ≤ 4095/4 := beforeOfBounds hr witnesses4095 (by
    have t := nCubeCap (c:=284) b6 pq (by norm_num)
    omega)
  have b8 : q ≤ 1440/4 := beforeOfBounds hr witnesses1440 (by
    have t := nCubeCap (c:=107) b7 pq (by norm_num)
    omega)
  have b9 : q ≤ 495/4 := beforeOfBounds hr witnesses495 (by
    have t := nCubeCap (c:=86) b8 pq (by norm_num)
    omega)
  have p1485 : ∀ v ∈ S,v≤1485 := by
    intro v hv
    have e : (v:ℚ)≤1485 := by linarith only [(hp _ hv).2,b9]
    exact_mod_cast e
  have weight1485 : (∑ r ∈ Finset.range (1485+1),(E r-12))=0 := by decide +kernel
  have n1485 := spectrumExcess S E 12 1485 4 (cnt q) hk p1485 he
  rw [weight1485] at n1485
  have b10 : q ≤ 119/4 := beforeOfBounds hr witnesses119 (by omega)
  have p357 : ∀ v ∈ S,v≤357 := by
    intro v hv
    have e : (v:ℚ)≤357 := by linarith only [(hp _ hv).2,b10]
    exact_mod_cast e
  have weight357 : (∑ r ∈ Finset.range (357+1),(E r-6))=0 := by decide +kernel
  have n357 := spectrumExcess S E 6 357 4 (cnt q) hk p357 he
  rw [weight357] at n357
  have b11 : q ≤ 55/4 := beforeOfBounds hr witnesses55 (by omega)
  have p165 : ∀ v ∈ S,v≤165 := by
    intro v hv
    have e : (v:ℚ)≤165 := by linarith only [(hp _ hv).2,b11]
    exact_mod_cast e
  have weight165 : (∑ r ∈ Finset.range (165+1),(E r-5))=0 := by decide +kernel
  have n165 := spectrumExcess S E 5 165 4 (cnt q) hk p165 he
  rw [weight165] at n165
  have b12 : q ≤ 35/4 := beforeOfBounds hr witnesses35 (by omega)
  have p105 : ∀ v ∈ S,v≤105 := by
    intro v hv
    have e : (v:ℚ)≤105 := by linarith only [(hp _ hv).2,b12]
    exact_mod_cast e
  have weight105 : (∑ r ∈ Finset.range (105+1),(E r-3))=2 := by decide +kernel
  have n105 := spectrumExcess S E 3 105 4 (cnt q) hk p105 he
  rw [weight105] at n105
  have b13 : q ≤ 32/4 := beforeOfBounds hr witnesses32 (by omega)
  have p96 : ∀ v ∈ S,v≤96 := by
    intro v hv
    have e : (v:ℚ)≤96 := by linarith only [(hp _ hv).2,b13]
    exact_mod_cast e
  have weight96 : (∑ r ∈ Finset.range (96+1),(E r-3))=1 := by decide +kernel
  have n96 := spectrumExcess S E 3 96 4 (cnt q) hk p96 he
  rw [weight96] at n96
  have b14 : q ≤ 15/4 := beforeOfBounds hr witnesses15 (by omega)
  exact b14

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

lemma codeCount (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
    (Codes a b).card = cnt ((a:ℚ)/(4*b)) := by
  let T := fun (a b : ℕ) => {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1%2=t.2.1%2 ∧ t.1%2=t.2.2%2 ∧ b*(t.1*t.2.1)*t.2.2=a*(t.1+t.2.1+t.2.2)}
  have ht : ∀ x y z, (x,y,z) ∈ T a b ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ b*(x*y)*z=a*(x+y+z) := fun _ _ _ => Iff.rfl
  have ft := tangentFinite ha hb _ ht
  exact (encodePairs ha hb _ ft ht).1.symm.trans (triangle_count hb _ ht)

lemma tinyImpossible {q : ℚ} (hr : IsRecord q) (hn : ¬∃ m : ℤ,4*q=m)
    (hthree : 3 ≤ cnt q) (hQ : q ≤ 15/4) {x y z : ℕ}
    (hx : 0<x) (hy : x≤y) (hz : y≤z) (hxy : x%2=y%2) (hxz : x%2=z%2)
    (hp : x*y≤45) (raw : ((x*y*z:ℕ):ℚ)/(x+y+z)=4*q)
    (hbig : x*y*z < (x*y-1)*(x+y+z)) : False := by
  let a := x*y*z
  let b := x+y+z
  have ha : 0<a := Nat.mul_pos (Nat.mul_pos hx (hx.trans_le hy)) (hx.trans_le (hy.trans hz))
  have hb : 0<b := by dsimp [b];omega
  have eq : (a:ℚ)/b=4*q := by simpa [a,b] using raw
  have qeq : (a:ℚ)/(4*b) = q := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [(div_eq_iff (by positivity)).mp eq]
  have nz : a%b≠0 := by
    intro h
    obtain ⟨m,em⟩ := Nat.dvd_of_mod_eq_zero h
    have e : (a:ℚ)=b*m := by exact_mod_cast em
    rw [e,mul_div_cancel_left₀ _ (by positivity)] at eq
    exact hn ⟨m,by simpa using eq.symm⟩
  have ah : a≤15*b := by
    have t := (div_eq_iff (show (b:ℚ)≠0 by positivity)).mp eq
    have e : (a:ℚ) ≤ 15*b := by nlinarith only [t,mul_le_mul_of_nonneg_right hQ (show 0 ≤ 4*(b:ℚ) by positivity)]
    exact_mod_cast e
  have pm : 0<x*y := Nat.mul_pos hx (hx.trans_le hy)
  have splitp : x*y-1+1=x*y := by omega
  have splitz : x*y*z=(x*y-1)*z+z := by rw [←add_one_mul,splitp]
  have zcap : z ≤ (x*y-1)*(x+y) := by
    rw [splitz,mul_add (x*y-1) (x+y) z] at hbig
    omega
  have tag := tinyBox x y hx hy hp hxy z (Finset.mem_Icc.mpr ⟨hz,zcap⟩) hxz nz ah hbig
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  change (Codes a b).card ≤ (if 12*b<a then 6 else if 7*b<a then 5 else if 3*b<a then 3 else 2) at tag
  have ce : (Codes a b).card=cnt q := (codeCount a b ha hb).trans (congrArg cnt qeq)
  rw [ce] at tag
  have prior : ∀ m : ℕ,m*b<a → (m:ℚ)/4<q := by
    intro m h
    have r : (m:ℚ) < (a:ℚ)/b := (lt_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    rw [eq] at r;linarith
  split_ifs at tag with h12 h7 h3
  · exact (Nat.not_lt_of_ge (tag.trans witnesses12)) (hr.2 _ (prior 12 h12))
  · exact (Nat.not_lt_of_ge (tag.trans witnesses7)) (hr.2 _ (prior 7 h7))
  · exact (Nat.not_lt_of_ge (tag.trans witnesses3)) (hr.2 _ (prior 3 h3))
  · omega

end A331042Certificate

open OMA.S_oeis_a331042
namespace A331042Certificate

lemma atLeastFive {q : ℚ} (hr : IsRecord q) (hn : ¬∃ m : ℤ,4*q=m) (h3 : 3≤cnt q)
    {a b : ℕ} (ha : 0<a) (hb : 0<b) (eq : (a:ℚ)/b=4*q)
    (T : Set (ℕ × ℕ × ℕ)) (ht : T.Finite)
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
      b*(x*y)*z=a*(x+y+z))
    (S : Finset ℕ) (hS : S=ht.toFinset.image (fun t => t.1*t.2.1))
    (hp : ∀ p ∈ S, 0<p ∧ (p:ℚ)≤12*q)
    (hmass : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter (fun d => d∣p)).card) :
    5 ≤ S.card := by
  have two := atLeastTwo hr hn h3 S hp hmass
  by_contra! bad
  have pm := parityProductCoding ha _ ht hT
  have tcount : T.ncard=cnt q := by
    have qa : (a:ℚ)/(4*b)=q := by
      apply (div_eq_iff (by positivity)).mpr
      linarith only [(div_eq_iff (by positivity)).mp eq]
    exact (triangle_count hb _ hT).trans (congrArg cnt qa)
  rw [tcount] at pm
  have ep : cnt q ≤ ∑ p ∈ S, ((Finset.Icc 1 (Nat.sqrt p)).filter
      (fun d => d∣p ∧ d%2=(p/d)%2)).card := hS.symm ▸ pm
  have hQ := fourAreSmall hr S (by omega) hp hmass ep
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp two
  have aux : ∀ p ∈ S, ∀ r ∈ S, p<r → False := by
    intro p hps r hrs lt
    have h45 : r≤45 := by
      have t := (hp _ hrs).2
      have e : (r:ℚ)≤45 := by linarith
      exact_mod_cast e
    rw [hS] at hps hrs
    obtain ⟨⟨x,y,z⟩,ht',rfl⟩ := Finset.mem_image.mp hrs
    obtain ⟨⟨u,v,w⟩,ht'',rfl⟩ := Finset.mem_image.mp hps
    obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := (hT _ _ _).mp (ht.mem_toFinset.mp ht')
    obtain ⟨hu,hv,hw,_,_,hf⟩ := (hT _ _ _).mp (ht.mem_toFinset.mp ht'')
    have hh := (bounds ha hu hv hw hf).1
    have lt' : u*v ≤ x*y-1 := by change u*v < x*y at lt;omega
    have big := hh.trans_le (Nat.mul_le_mul_left b lt')
    have hsum : 0<x+y+z := by omega
    have cross : b*(x*y*z)=a*(x+y+z) := by simpa only [mul_assoc] using he
    have strict : x*y*z < (x*y-1)*(x+y+z) := Nat.lt_of_mul_lt_mul_left (calc
      b*(x*y*z) = a*(x+y+z) := cross
      _ < (b*(x*y-1))*(x+y+z) := Nat.mul_lt_mul_of_pos_right big hsum
      _ = _ := by ring)
    have crossQ : ((x*y*z:ℕ):ℚ)/(x+y+z)=(a:ℚ)/b := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast (calc (x*y*z)*b = b*(x*y*z) := mul_comm _ _
        _ = _ := cross)
    exact tinyImpossible hr hn h3 hQ hx hy hz hxy hxz h45 (crossQ.trans eq) strict
  rcases lt_or_gt_of_ne hne with he|he
  · exact aux _ hu _ hv he
  · exact aux _ hv _ hu he
end A331042Certificate

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.sigma
open ArithmeticFunction OMA.S_oeis_a331042 A331042Certificate
namespace OMA.R_oeis_a331042_R2

private lemma three {q : ℚ} (hr : IsRecord q)
    (hs : 2 ≤ Set.ncard {q' : ℚ | IsRecord q' ∧ q' < q}) : 2 < cnt q := by
  have hs' : 1 < Set.ncard {q' : ℚ | IsRecord q' ∧ q' < q} := hs
  obtain ⟨u,⟨hu,h₁⟩,v,⟨hv,h₂⟩,e⟩ := (Set.one_lt_ncard
    (Set.finite_of_ncard_pos (lt_trans Nat.one_pos hs'))).mp hs'
  rcases lt_or_gt_of_ne e with h|h
  · exact lt_of_le_of_lt (show 2 ≤ cnt v from lt_of_le_of_lt hu.1 (hv.2 u h)) (hr.2 v h₂)
  · exact lt_of_le_of_lt (show 2 ≤ cnt u from lt_of_le_of_lt hv.1 (hu.2 v h)) (hr.2 u h₁)

private lemma record_pos {q : ℚ} (hr : IsRecord q) : 0 < q := by
  have hh := hr.1
  unfold cnt at hh
  obtain ⟨⟨i,j,k⟩,ht,h⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos hh)).mp hh
  unfold IsTri at ht
  dsimp only at ht
  have m : 0 < i+j+k := by omega
  have a : (2 : ℚ)*i < ((i+j+k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2*i < i+j+k)
  have b : (2 : ℚ)*j < ((i+j+k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2*j < i+j+k)
  have c : (2 : ℚ)*k < ((i+j+k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2*k < i+j+k)
  rw [← h]
  unfold r2
  dsimp only
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)) (sub_pos.mpr c)) (by positivity)

/-- The separate lower bound on Rich in H2 never obstructs the choice of an
integer comparator. No search in the conjectural record sequence is needed. -/
lemma richComparator (K : ℕ) (hK : 0<K) :
    516*K^3 ≤ ∑ d ∈ ((2:ℕ)^(33*K^2)).divisors,d.divisors.card := by
  have h := tauThreePrimePower Nat.prime_two (33*K^2)
  have eq : (ζ * σ 0) ((2:ℕ)^(33*K^2)) =
      ∑ d ∈ ((2:ℕ)^(33*K^2)).divisors,d.divisors.card := by
    rw [zeta_mul_apply];simp only [sigma_zero_apply]
  rw [←eq]
  have h4 : K^3 ≤ K^4 := Nat.pow_le_pow_right hK (by decide)
  nlinarith only [h,h4]

/-- Exactly five different tangency products. This is a single finite,
although very large, decidable integer comparison. -/
def H1 : Prop :=
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  let K : ℕ := 5
  let M : ℕ := 129729600
  ∀ b a : ℕ, 1 < b → 0 < a → a.Coprime b → b ≤ (12*M+1)^2 → a ≤ 4*b*M →
      ((Codes a b).image (fun d => d.1*d.2)).card = K →
      3 ≤ (Codes a b).card → (Codes a b).card ≤ 258*K^3 →
      ∃ m : ℕ, 0 < m ∧ b*m < a ∧ (Codes a b).card ≤ (Codes m 1).card
/-- For each larger product-spectrum size K, choose any sufficiently rich
integer M, then check a finite rectangle. The rich integer always exists,
independently of this comparison (2^(33 K²) is an explicit fallback). -/
def H2 : Prop :=
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  let Rich := fun M : ℕ => ∑ d ∈ M.divisors, d.divisors.card
  ∀ K : ℕ, 6 ≤ K → ∃ M : ℕ, 0 < M ∧ 516*K^3 ≤ Rich M ∧
    ∀ b a : ℕ, 1 < b → 0 < a → a.Coprime b → b ≤ (12*M+1)^2 → a ≤ 4*b*M →
      ((Codes a b).image (fun d => d.1*d.2)).card = K →
      3 ≤ (Codes a b).card → (Codes a b).card ≤ 258*K^3 →
      ∃ m : ℕ, 0 < m ∧ b*m < a ∧ (Codes a b).card ≤ (Codes m 1).card
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331042.main := by
  intro pairCase manyCase q hr hs
  by_contra hn
  let Codes := fun (a b : ℕ) =>
    ((Finset.Icc 1 (Nat.sqrt (3*a/b))) ×ˢ (Finset.Icc 1 (3*a/b))).filter fun d =>
      let x := d.1
      let y := d.2
      let z := a*(x+y)/(b*(x*y)-a)
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z)
  let Rich := fun M : ℕ => ∑ d ∈ M.divisors, d.divisors.card
  let core := fun (K M : ℕ) => ∀ b a : ℕ, 1 < b → 0 < a → a.Coprime b → b ≤ (12*M+1)^2 → a ≤ 4*b*M →
      ((Codes a b).image (fun d => d.1*d.2)).card = K →
      3 ≤ (Codes a b).card → (Codes a b).card ≤ 258*K^3 →
      ∃ m : ℕ, 0 < m ∧ b*m < a ∧ (Codes a b).card ≤ (Codes m 1).card
  change core 5 129729600 at pairCase
  change ∀ K : ℕ, 6 ≤ K → ∃ M : ℕ, 0 < M ∧ 516*K^3 ≤ Rich M ∧ core K M at manyCase
  let a := (4*q).num.natAbs
  let b := (4*q).den
  have hpos : 0 < (4*q).num := Rat.num_pos.mpr (mul_pos (by norm_num) (record_pos hr))
  have ha : 0 < a := Int.natAbs_pos.mpr hpos.ne'
  have hb : 0 < b := Rat.den_pos _
  have hc : a.Coprime b := Rat.reduced _
  have eq : (a:ℚ)/b = 4*q := by
    unfold a b
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg hpos.le,Rat.num_div_den]
  have bgt : 1 < b := by
    by_contra! h
    have he : b=1 := by omega
    rw [he,Nat.cast_one,div_one] at eq
    exact hn ⟨a,by simpa using eq.symm⟩
  have qeq : (a:ℚ)/(4*b) = q := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [(div_eq_iff (by positivity)).mp eq]
  let T := fun (a b : ℕ) => {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1%2=t.2.1%2 ∧ t.1%2=t.2.2%2 ∧ b*(t.1*t.2.1)*t.2.2=a*(t.1+t.2.1+t.2.2)}
  have tt : ∀ u v x y z, (x,y,z) ∈ T u v ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧
      x%2=z%2 ∧ v*(x*y)*z=u*(x+y+z) := fun _ _ _ _ _ => Iff.rfl
  have tf := tangentFinite ha hb _ (tt a b)
  have cardq : (T a b).ncard = cnt q := qeq ▸ triangle_count hb _ (tt a b)
  have enc := encodePairs ha hb _ tf (tt a b)
  change (T a b).ncard=(Codes a b).card ∧ _ at enc
  let S := tf.toFinset.image (fun t => t.1*t.2.1)
  let K := S.card
  have hsp : ∀ p ∈ S, 0 < p ∧ (p:ℚ) ≤ 12*q := by
    intro p hp
    obtain ⟨⟨x,y,z⟩,ht,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy,hz,_,_,he⟩ := (tt _ _ _ _ _).mp (tf.mem_toFinset.mp ht)
    have hu := (bounds ha hx hy hz he).2
    have bpos : (0:ℚ)<b := by exact_mod_cast hb
    have hc' : (b:ℚ) * (x*y) ≤ 3*a := by exact_mod_cast hu
    have aq := (div_eq_iff (ne_of_gt bpos)).mp eq
    constructor
    · exact Nat.mul_pos hx (hx.trans_le hy)
    · change ((x*y:ℕ):ℚ) ≤ 12*q
      push_cast
      apply le_of_mul_le_mul_left (a:=(b:ℚ)) _ bpos
      linarith only [hc',aq]
  have mass := productCoding ha _ tf (tt a b)
  rw [cardq] at mass
  have h3 : 3 ≤ cnt q := three hr hs
  have five : 5 ≤ K := atLeastFive hr hn h3 ha hb eq _ tf (tt a b) S rfl hsp mass
  have two : 2≤K := by omega
  have upper : cnt q ≤ 258*K^3 := densitySharp hr S hsp mass
  have chooseBound : ∃ M : ℕ, q ≤ (M:ℚ) ∧ core K M := by
    by_cases small : K=5
    · refine ⟨129729600,?_,by simpa [small] using pairCase⟩
      apply beforeOfBounds hr lower129729600
      simpa [small] using upper.trans (show 258*K^3 ≤ 34020 by rw [small]; decide)
    · obtain ⟨M,hM,richM,caseM⟩ := manyCase K (by omega)
      refine ⟨M,beforeOfBounds hr ?_ upper,caseM⟩
      have ht := manyTriangles M hM
      have he : Rich M=(ζ * σ 0) M := by rw [zeta_mul_apply]; simp only [Rich,sigma_zero_apply]
      rw [he] at richM
      omega
  obtain ⟨M,hq,hcore⟩ := chooseBound
  have numBound : a ≤ 4*b*M := by
    have g := (div_eq_iff (show (b:ℚ)≠0 by positivity)).mp eq
    have h : (a:ℚ) ≤ 4*b*M := by nlinarith only [g, mul_le_mul_of_nonneg_left hq (show 0 ≤ 4*(b:ℚ) by positivity)]
    exact_mod_cast h
  have denBound := denominatorOfSpectrum ha hb hc _ tf (tt a b) numBound two
  have hcard : cnt q=(Codes a b).card := cardq.symm.trans enc.1
  have hspec : ((Codes a b).image (fun d => d.1*d.2)).card = K := congrArg Finset.card enc.2.symm
  obtain ⟨m,hm,hmq,hmass⟩ := hcore b a bgt ha hc denBound numBound hspec
    (hcard ▸ h3) (hcard ▸ upper)
  have mt := tangentFinite hm Nat.one_pos _ (tt m 1)
  have em := (encodePairs hm Nat.one_pos _ mt (tt m 1)).1
  change (T m 1).ncard=(Codes m 1).card at em
  have e : (Codes m 1).card = cnt ((m:ℚ)/4) := by
    rw [←em]; simpa using triangle_count Nat.one_pos _ (tt m 1)
  have mq : (m:ℚ)/4 < q := by
    have u : (m:ℚ) < (a:ℚ)/b := (lt_div_iff₀ (by positivity)).mpr (by exact_mod_cast (mul_comm b m ▸ hmq))
    rw [eq] at u
    linarith
  rw [←hcard,e] at hmass
  exact (Nat.not_lt_of_ge hmass) (hr.2 _ mq)

end OMA.R_oeis_a331042_R2


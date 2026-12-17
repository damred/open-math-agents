import OMAStatements.S_mo_386051
import Mathlib

/-!
# A constructible nonregular bicentric fifteen-gon

Source: Fedor Nilov, https://mathoverflow.net/questions/386051 (the case n = 15).
Credit: @damred.
Inspiration: @davidNbreslauer's Left to Solve note #777904 suggested
lemniscatic 3- and 5-torsion. Here we use a direct algebraic construction;
we need no elliptic curve or elliptic function theorems.

Write the unit upper semicircle as (1−2x, 2√(x(1−x))). For suitable
parameters h and x the next parameter y satisfies a symmetric biquadratic
D(h,x,y) = 0. The two roots correspond to the two directions of travel.
All we use of that intuition is a polynomial identity for the two roots
and the rational function dbl. It lets us combine the parameters for
indices 3 and 5 into a cycle of length 15. Rational intervals separate
the roots and determine the signs in the unsquared tangency equations.

The second half verifies the Euclidean geometry, including containment
of the entire disk by vertical slices of the convex hull.
-/

namespace BicentricFifteen

open OMA.S_mo_386051

noncomputable section

theorem cz : Constructible 0 := fun K _ => K.zero_mem
theorem co : Constructible 1 := fun K _ => K.one_mem
theorem cn (k : ℕ) : Constructible (↑k) := by
  intro K _
  induction k with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact K.add_mem ih K.one_mem
theorem ct : Constructible 2 := by
  simpa using cn 2

theorem cadd {x y : ℝ} (a : Constructible x) (b : Constructible y) :
    Constructible (x + y) := fun K h => K.add_mem (a K h) (b K h)
theorem csub {x y : ℝ} (a : Constructible x) (b : Constructible y) :
    Constructible (x - y) := fun K h => K.sub_mem (a K h) (b K h)
theorem cmul {x y : ℝ} (a : Constructible x) (b : Constructible y) :
    Constructible (x * y) := fun K h => K.mul_mem (a K h) (b K h)
theorem cdiv {x y : ℝ} (a : Constructible x) (b : Constructible y) :
    Constructible (x / y) := fun K h => K.div_mem (a K h) (b K h)
theorem csq {x : ℝ} (a : Constructible x) :
    Constructible (x ^ 2) := fun K h => K.pow_mem (a K h) _
theorem csqrt {x : ℝ} (a : Constructible x) :
    Constructible (Real.sqrt x) := fun K h => h x (a K h)

theorem unsq {x : ℝ} (a : Constructible (x ^ 2)) : Constructible x := by
  have hh := csqrt a
  rw [Real.sqrt_sq_eq_abs] at hh
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h] at hh
  · rw [abs_of_nonpos h] at hh
    intro K sq
    simpa only [neg_neg] using K.neg_mem (hh K sq)

/-- A root is constructible if its quadratic equation is, with nonzero leading term. -/
theorem quadratic {a b c x : ℝ} (ha : Constructible a) (hb : Constructible b)
    (hc : Constructible c) (ne : a ≠ 0) (eq : a*x^2 + b*x + c = 0) :
    Constructible x := by
  have sd : Constructible ((2*a*x+b)^2) := by
    rw [show (2*a*x+b)^2 = b^2 - (2*2)*a*c by linear_combination 4*a * eq]
    exact csub (csq hb) (cmul (cmul (cmul ct ct) ha) hc)
  have hx := cdiv (csub (unsq sd) hb) (cmul ct ha)
  rwa [show (2*a*x+b-b)/(2*a) = x by field_simp; ring] at hx

/-- The symmetric relation on three abscissas. -/
def D (x y z : ℝ) : ℝ :=
  (1+x*y)^2 * z^2 - 2*(x+y)*(1-x*y)*z + (x-y)^2

def dbl (x : ℝ) : ℝ := 4*x*(1-x^2) / (1+x^2)^2

theorem cD {x y z : ℝ} (cx : Constructible x) (cy : Constructible y)
    (hxy : 0 ≤ x*y) (hz : D x y z = 0) : Constructible z := by
  have aux : Constructible (-(2 * (x+y) * (1-x*y))) := by
    intro K hk
    exact K.neg_mem (cmul (cmul ct (cadd cx cy)) (csub co (cmul cx cy)) K hk)
  apply quadratic (csq (cadd co (cmul cx cy))) aux (csq (csub cx cy)) (by positivity)
  simpa only [D, neg_mul, sub_eq_add_neg] using hz

theorem cdbl {x : ℝ} (cx : Constructible x) : Constructible (dbl x) :=
  cdiv (cmul (cmul (by simpa using cn 4) cx) (csub co (csq cx)))
       (csq (cadd co (csq cx)))

theorem D12 {x y z : ℝ} (e : D x y z = 0) : D y x z = 0 := by
  unfold D at *
  linear_combination e
theorem D23 {x y z : ℝ} (e : D x y z = 0) : D x z y = 0 := by
  unfold D at *
  linear_combination e
theorem Drot {x y z : ℝ} (e : D x y z = 0) : D y z x = 0 :=
  D23 (D12 e)

/-- The two roots of `D x w` are related to the doubles of both arguments.
This purely algebraic identity is the only addition-law calculation needed. -/
theorem join {x w y z : ℝ} (h : 0 ≤ x*w) (e : D x w y = 0) (f : D x w z = 0)
    (n : y ≠ z) : D y z (dbl x) = 0 := by
  let L := (1+x*w)^2
  let U := 2*(x+w)*(1-x*w)
  let V := (x-w)^2
  change L*y^2-U*y+V = 0 at e
  change L*z^2-U*z+V = 0 at f
  have S : L*(y+z) = U := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr n)
    linear_combination e - f
  have P : L*(y*z) = V := by linear_combination y * S - e
  have Ln : L^2 ≠ 0 := by unfold L; positivity
  apply (mul_right_inj' Ln).mp
  rw [mul_zero]
  change L^2 * D y z (dbl x) = 0
  calc
    _ = (L+L*(y*z))^2*(dbl x)^2 - 2*(L*(y+z))*(L-L*(y*z))*dbl x +
        ((L*(y+z))^2-4*L*(L*(y*z))) := by unfold D; ring
    _ = 0 := by
      rw [P,S]
      unfold L V U dbl
      field_simp
      ring

theorem Ddbl (x : ℝ) : D x x (dbl x) = 0 := by
  unfold D dbl
  field_simp
  ring

def P (x : ℝ) := x^8 + 52*x^6 - 26*x^4 - 12*x^2 + 1

theorem doubleFive {x : ℝ} (p : P x = 0) : dbl (dbl x) = x := by
  unfold P at p
  unfold dbl
  field_simp
  linear_combination -x * (x^4 - 2*x^2 + 5) * (x^4 + 6*x^2 - 3) * p

theorem doubleThree {x : ℝ} (p : x^4+6*x^2-3 = 0) : dbl x = x := by
  unfold dbl
  field_simp
  linear_combination -x * p

/-- Rational enclosures are used only to select and order the real roots. -/
def Box (x l u : ℝ) : Prop := l ≤ x ∧ x ≤ u

namespace Box

variable {x l u y p q : ℝ}

theorem one : Box 1 1 1 := ⟨le_rfl, le_rfl⟩
theorem val (x : ℝ) : Box x x x := ⟨le_rfl, le_rfl⟩

theorem add (a : Box x l u) (b : Box y p q) : Box (x+y) (l+p) (u+q) :=
  ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

theorem sub (a : Box x l u) (b : Box y p q) : Box (x-y) (l-q) (u-p) :=
  ⟨sub_le_sub a.1 b.2, sub_le_sub a.2 b.1⟩

theorem mul (a : Box x l u) (b : Box y p q) (hl : 0 ≤ l) (hp : 0 ≤ p) :
    Box (x*y) (l*p) (u*q) :=
  ⟨mul_le_mul a.1 b.1 hp (hl.trans a.1), mul_le_mul a.2 b.2 (hp.trans b.1)
    (hl.trans (a.1.trans a.2))⟩

theorem sq (a : Box x l u) (hl : 0 ≤ l) : Box (x^2) (l^2) (u^2) :=
  ⟨(sq_le_sq₀ hl (hl.trans a.1)).mpr a.1,
    (sq_le_sq₀ (hl.trans a.1) (hl.trans (a.1.trans a.2))).mpr a.2⟩

theorem div (a : Box x l u) (b : Box y p q) (hl : 0 ≤ l) (hp : 0 < p) :
    Box (x/y) (l/q) (u/p) :=
  ⟨div_le_div₀ (hl.trans a.1) a.1 (hp.trans_le b.1) b.2,
    div_le_div₀ (hl.trans (a.1.trans a.2)) a.2 hp b.1⟩

theorem lift (a : Box x l u) (hp : p ≤ l) (hq : u ≤ q) : Box x p q :=
  ⟨hp.trans a.1, a.2.trans hq⟩

theorem db (a : Box x l u) (hl : 0 ≤ l) (hu : u ≤ 1) :
    Box (dbl x) (4*l*(1-u^2)/(1+u^2)^2) (4*u*(1-l^2)/(1+l^2)^2) := by
  have h : 0 ≤ 1 - u^2 := by
    have hn : 0 ≤ u := hl.trans (a.1.trans a.2)
    nlinarith
  exact (((val 4).mul a (by norm_num) hl).mul (one.sub (a.sq hl)) (by positivity) h).div
    ((one.add (a.sq hl)).sq (by positivity)) (by positivity) (by positivity)

theorem delta (a : Box x l u) (b : Box y p q) (hl : 0 ≤ l) (hp : 0 ≤ p)
    (hu : u ≤ p) (hq : q ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    Box (D x y z)
      ((1+l*p)^2 * z^2 - 2*(u+q)*(1-l*p)*z + (p-u)^2)
      ((1+u*q)^2 * z^2 - 2*(l+p)*(1-u*q)*z + (q-l)^2) := by
  have pq : p ≤ q := b.1.trans b.2
  have ux : 0 ≤ u := hl.trans (a.1.trans a.2)
  have hpos : 0 ≤ 1-u*q := by nlinarith [hu.trans (pq.trans hq)]
  have xy := a.mul b hl hp
  have A := ((one.add xy).sq (by positivity)).mul (val (z^2)) (by positivity) (by positivity)
  have B := (((val 2).mul (a.add b) (by norm_num) (by positivity)).mul
    (one.sub xy) (by positivity) hpos).mul (val z) (by positivity) hz
  unfold D
  rw [show (x-y)^2 = (y-x)^2 by ring]
  exact (A.sub B).add ((b.sub a).sq (sub_nonneg.mpr hu))

end Box

/-- The order-five factor is a quadratic in the square, over ℚ(√5). -/
theorem makeA : ∃ a : ℝ, Box a 0.270889 0.270890 ∧ P a = 0 ∧ Constructible a := by
  obtain ⟨a, ha, pa⟩ := intermediate_value_Icc' (f := P)
    (show (0.270889 : ℝ) ≤ 0.270890 by norm_num)
    (by unfold P; fun_prop) (show (0 : ℝ) ∈ Set.Icc (P 0.270890) (P 0.270889) by norm_num [P])
  refine ⟨a, ha, pa, ?_⟩
  obtain ⟨hl,hu⟩ := ha
  have an : a ≠ 0 := by linarith
  have pos : 0 < 1-a^2 := by nlinarith
  let q := (1-6*a^2+9*a^4)/(a^2*(1-a^2))
  have q2 : q^2 = 80 := by
    unfold q
    rw [div_pow, div_eq_iff (by positivity : (a^2*(1-a^2))^2 ≠ 0)]
    unfold P at pa
    linear_combination pa
  have cq : Constructible q := by
    apply unsq
    rw [q2]
    simpa using cn 80
  have qn : 9+q ≠ 0 := by
    intro e
    rw [show q = -9 by linarith] at q2
    norm_num at q2
  apply unsq
  have cm : Constructible (-(6+q)) := by
    intro K h
    exact K.neg_mem (cadd (by simpa using cn 6) cq K h)
  apply quadratic (cadd (by simpa using cn 9) cq) cm co qn
  have hw : q*(a^2*(1-a^2))=1-6*a^2+9*a^4 :=
    div_mul_cancel₀ _ (by positivity)
  linear_combination -hw

theorem makeB : ∃ b : ℝ, Box b 0.681250 0.681251 ∧ dbl b = b ∧ Constructible b := by
  let Q (x : ℝ) := x^4+6*x^2-3
  obtain ⟨b, hb, pb⟩ := intermediate_value_Icc (f := Q)
    (show (0.681250 : ℝ) ≤ 0.681251 by norm_num)
    (by unfold Q; fun_prop) (show (0 : ℝ) ∈ Set.Icc (Q 0.681250) (Q 0.681251) by norm_num [Q])
  refine ⟨b, hb, doubleThree pb, ?_⟩
  apply unsq
  have cm : Constructible (-3) := fun K h => K.neg_mem ((show Constructible 3 by simpa using cn 3) K h)
  apply quadratic co (by simpa using cn 6) cm one_ne_zero
  unfold Q at pb
  linear_combination pb

theorem rootH {b c : ℝ} (X : Box b 0.681250 0.681251) (Y : Box c 0.87144 0.87147) :
    ∃ h : ℝ, Box h 0.030 0.031 ∧ D b c h = 0 := by
  have eval {z : ℝ} (hz : 0 ≤ z) := X.delta Y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
  have lo := eval (show (0 : ℝ) ≤ 0.030 by norm_num)
  have hi := eval (show (0 : ℝ) ≤ 0.031 by norm_num)
  unfold Box at lo hi
  norm_num at lo hi
  exact intermediate_value_Icc' (f := D b c)
    (show (0.030 : ℝ) ≤ 0.031 by norm_num)
    (by unfold D; fun_prop) (show (0 : ℝ) ∈ Set.Icc (D b c 0.031) (D b c 0.030) by
       constructor <;> linarith only [lo.1,lo.2,hi.1,hi.2])

theorem rootT {a b : ℝ} (X : Box a 0.270889 0.270890) (Y : Box b 0.681250 0.681251) :
    ∃ t : ℝ, Box t 0.121 0.123 ∧ D a b t = 0 := by
  have eval {z : ℝ} (hz : 0 ≤ z) := X.delta Y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
  have lo := eval (show (0 : ℝ) ≤ 0.121 by norm_num)
  have hi := eval (show (0 : ℝ) ≤ 0.123 by norm_num)
  unfold Box at lo hi
  norm_num at lo hi
  exact intermediate_value_Icc' (f := D a b)
    (show (0.121 : ℝ) ≤ 0.123 by norm_num)
    (by unfold D; fun_prop) (show (0 : ℝ) ∈ Set.Icc (D a b 0.123) (D a b 0.121) by
       constructor <;> linarith only [lo.1,lo.2,hi.1,hi.2])

theorem rootD {b c : ℝ} (X : Box b 0.681250 0.681251) (Y : Box c 0.87144 0.87147) :
    ∃ d : ℝ, Box d 0.465 0.467 ∧ D b c d = 0 := by
  have eval {z : ℝ} (hz : 0 ≤ z) := X.delta Y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
  have lo := eval (show (0 : ℝ) ≤ 0.465 by norm_num)
  have hi := eval (show (0 : ℝ) ≤ 0.467 by norm_num)
  unfold Box at lo hi
  norm_num at lo hi
  exact intermediate_value_Icc (f := D b c)
    (show (0.465 : ℝ) ≤ 0.467 by norm_num)
    (by unfold D; fun_prop) (show (0 : ℝ) ∈ Set.Icc (D b c 0.465) (D b c 0.467) by
       constructor <;> linarith only [lo.1,lo.2,hi.1,hi.2])

theorem rootS {a b : ℝ} (X : Box a 0.270889 0.270890) (Y : Box b 0.681250 0.681251) :
    ∃ s : ℝ, Box s 0.984 0.986 ∧ D a b s = 0 := by
  have eval {z : ℝ} (hz : 0 ≤ z) := X.delta Y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
  have lo := eval (show (0 : ℝ) ≤ 0.984 by norm_num)
  have hi := eval (show (0 : ℝ) ≤ 0.986 by norm_num)
  unfold Box at lo hi
  norm_num at lo hi
  exact intermediate_value_Icc (f := D a b)
    (show (0.984 : ℝ) ≤ 0.986 by norm_num)
    (by unfold D; fun_prop) (show (0 : ℝ) ∈ Set.Icc (D a b 0.984) (D a b 0.986) by
       constructor <;> linarith only [lo.1,lo.2,hi.1,hi.2])

/-- In cyclic order from the rightmost point, h,t,a,d,b,c,s label vertices 1 through 7.
The order-three and order-five choices are b and a respectively; c is the double of a.
The pairs (h,d) and (t,s) are obtained as the two roots for (b,c) and (a,b). -/
structure Numbers where
  h : ℝ
  t : ℝ
  a : ℝ
  d : ℝ
  b : ℝ
  c : ℝ
  s : ℝ
  H : Box h 0.030 0.031
  T : Box t 0.121 0.123
  A : Box a 0.270889 0.270890
  Bd : Box d 0.465 0.467
  B : Box b 0.681250 0.681251
  C : Box c 0.87144 0.87147
  S : Box s 0.984 0.986
  buildH : Constructible h
  buildT : Constructible t
  buildA : Constructible a
  buildD : Constructible d
  buildB : Constructible b
  buildC : Constructible c
  buildS : Constructible s
  da : dbl a = c
  db : dbl b = b
  dc : dbl c = a
  bch : D b c h = 0
  bcd : D b c d = 0
  abt : D a b t = 0
  absRoot : D a b s = 0

theorem makeNumbers : Nonempty Numbers := by
  obtain ⟨a,A,pa,ca⟩ := makeA
  obtain ⟨b,B,db,cb⟩ := makeB
  let c := dbl a
  have C : Box c 0.87144 0.87147 :=
    (A.db (by norm_num) (by norm_num)).lift (by norm_num) (by norm_num)
  have cc : Constructible c := cdbl ca
  have bc : 0 ≤ b*c := mul_nonneg (by linarith only [B.1]) (by linarith only [C.1])
  have ab : 0 ≤ a*b := mul_nonneg (by linarith only [A.1]) (by linarith only [B.1])
  obtain ⟨h,H,bch⟩ := rootH B C
  obtain ⟨t,T,abt⟩ := rootT A B
  obtain ⟨d,Dd,bcd⟩ := rootD B C
  obtain ⟨s,S,absRoot⟩ := rootS A B
  exact ⟨⟨h,t,a,d,b,c,s,H,T,A,Dd,B,C,S,
    cD cb cc bc bch, cD ca cb ab abt, ca, cD cb cc bc bcd, cb, cc, cD ca cb ab absRoot,
    rfl, db, doubleFive pa, bch, bcd, abt, absRoot⟩⟩

theorem other {x y z p q : ℝ} (hxy : 0 ≤ x*y)
    (ez : D x y z = 0) (ep : D x y p = 0) (eq : D x y q = 0)
    (pn : p ≠ q) (zn : z ≠ q) : z = p := by
  unfold D at *
  have s (w : ℝ) (e : (1+x*y)^2*w^2 - 2*(x+y)*(1-x*y)*w + (x-y)^2 = 0)
      (n : w ≠ q) : (1+x*y)^2*(w+q) = 2*(x+y)*(1-x*y) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr n)
    linear_combination e - eq
  exact add_right_cancel (mul_left_cancel₀ (by positivity : (1+x*y)^2 ≠ 0)
    ((s z ez zn).trans (s p ep pn).symm))

structure Adjacent (n : Numbers) : Prop where
  hht : D n.h n.h n.t = 0
  hta : D n.h n.t n.a = 0
  had : D n.h n.a n.d = 0
  hdb : D n.h n.d n.b = 0
  hbc : D n.h n.b n.c = 0
  hcs : D n.h n.c n.s = 0
  hss : D n.h n.s n.s = 0

/-- Close the fifteen-cycle using only the symmetric biquadratic. -/
theorem adjacent (n : Numbers) : Adjacent n := by
  have hd : n.h ≠ n.d := by linarith only [n.H.2,n.Bd.1]
  have ts : n.t ≠ n.s := by linarith only [n.T.2,n.S.1]
  have ab : n.a ≠ n.b := by linarith only [n.A.2,n.B.1]
  have bc : n.b ≠ n.c := by linarith only [n.B.2,n.C.1]
  have h0 : 0 ≤ n.h := by linarith only [n.H.1]
  have t0 : 0 ≤ n.t := by linarith only [n.T.1]
  have a0 : 0 ≤ n.a := by linarith only [n.A.1]
  have d0 : 0 ≤ n.d := by linarith only [n.Bd.1]
  have b0 : 0 ≤ n.b := by linarith only [n.B.1]
  have c0 : 0 ≤ n.c := by linarith only [n.C.1]
  have s0 : 0 ≤ n.s := by linarith only [n.S.1]
  have hdb := join (mul_nonneg b0 c0) n.bch n.bcd hd
  have hda := join (mul_nonneg c0 b0) (D12 n.bch) (D12 n.bcd) hd
  have tsc := join (mul_nonneg a0 b0) n.abt n.absRoot ts
  have tsb := join (mul_nonneg b0 a0) (D12 n.abt) (D12 n.absRoot) ts
  rw [n.db] at hdb tsb
  rw [n.dc] at hda
  rw [n.da] at tsc
  have dh : dbl n.h = n.t := by
    apply other (mul_nonneg a0 b0) (join (mul_nonneg h0 d0) hda hdb ab) n.abt n.absRoot ts
    have H := (n.H.db (by norm_num) (by norm_num)).2
    linarith only [H,n.S.1]
  have dd : dbl n.d = n.s := by
    apply other (mul_nonneg a0 b0) (join (mul_nonneg d0 h0) (D12 hda) (D12 hdb) ab)
      n.absRoot n.abt ts.symm
    have H := (n.Bd.db (by norm_num) (by norm_num)).1
    linarith only [H,n.T.2]
  have ds : dbl n.s = n.h := by
    apply other (mul_nonneg b0 c0) (join (mul_nonneg s0 t0) (D12 tsb) (D12 tsc) bc)
      n.bch n.bcd hd
    have H := (n.S.db (by norm_num) (by norm_num)).2
    linarith only [H,n.Bd.1]
  have ath := join (mul_nonneg s0 b0) (D12 (Drot n.absRoot)) (Drot tsb)
    (show n.a ≠ n.t by linarith only [n.T.2,n.A.1])
  rw [ds] at ath
  have hcs := join (mul_nonneg d0 b0) (Drot hdb) (D12 (D23 n.bcd))
    (show n.h ≠ n.c by linarith only [n.H.2,n.C.1])
  rw [dd] at hcs
  refine ⟨?_, D12 (D23 (D12 ath)), D23 hda, hdb, Drot (Drot n.bch), hcs, ?_⟩
  · rw [← dh]; exact Ddbl n.h
  · exact Drot (Drot (show D n.s n.s n.h = 0 by rw [← ds]; exact Ddbl n.s))

def side (h x y : ℝ) : ℝ := x+y-h-(2+h)*x*y

theorem side_pos {x l u y p q h : ℝ} (X : Box x l u) (Y : Box y p q)
    (H : Box h 0.030 0.031) (hl : 0 ≤ l) (hp : 0 ≤ p)
    (r : (2+(0.031:ℝ))*u*q ≤ l+p-0.031) :
    0 ≤ side h x y := by
  have aux := (((Box.val 2).add H).mul X (by norm_num) hl).mul Y
    (by positivity) hp
  unfold side
  linarith only [r,X.1,Y.1,H.2,aux.2]

structure Arc where
  w : Fin 8 → ℝ
  start : w 0 = 0
  mono : StrictMono w
  first : Box (w 1) 0.030 0.031
  last : Box (w 7) 0.984 0.986
  make : ∀ i, Constructible (w i)
  edge : ∀ i : Fin 7, D (w 1) (w i.castSucc) (w i.succ) = 0 ∧
    0 ≤ side (w 1) (w i.castSucc) (w i.succ)
  closing : D (w 1) (w 7) (w 7) = 0 ∧ side (w 1) (w 7) (w 7) ≤ 0

theorem giveArc : Nonempty Arc := by
  obtain ⟨n⟩ := makeNumbers
  have E := adjacent n
  refine ⟨⟨![0, n.h, n.t, n.a, n.d, n.b, n.c, n.s], rfl, ?_, n.H, n.S, ?_, ?_, E.hss, ?_⟩⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change 0 < n.h
      linarith only [n.H.1]
    · change n.h < n.t
      linarith only [n.H.2, n.T.1]
    · change n.t < n.a
      linarith only [n.T.2, n.A.1]
    · change n.a < n.d
      linarith only [n.A.2, n.Bd.1]
    · change n.d < n.b
      linarith only [n.Bd.2, n.B.1]
    · change n.b < n.c
      linarith only [n.B.2, n.C.1]
    · change n.c < n.s
      linarith only [n.C.2, n.S.1]
  · intro i
    fin_cases i
    · exact cz
    · exact n.buildH
    · exact n.buildT
    · exact n.buildA
    · exact n.buildD
    · exact n.buildB
    · exact n.buildC
    · exact n.buildS
  · intro i
    fin_cases i
    · change D n.h 0 n.h = 0 ∧ 0 ≤ side n.h 0 n.h
      simp [D, side]
      ring
    · exact ⟨E.hht, side_pos n.H n.T n.H (by norm_num) (by norm_num)
        (by norm_num)⟩
    · exact ⟨E.hta, side_pos n.T n.A n.H (by norm_num) (by norm_num)
        (by norm_num)⟩
    · exact ⟨E.had, side_pos n.A n.Bd n.H (by norm_num) (by norm_num)
        (by norm_num)⟩
    · exact ⟨E.hdb, side_pos n.Bd n.B n.H (by norm_num) (by norm_num)
        (by norm_num)⟩
    · exact ⟨E.hbc, side_pos n.B n.C n.H (by norm_num) (by norm_num)
        (by norm_num)⟩
    · exact ⟨E.hcs, side_pos n.C n.S n.H (by norm_num) (by norm_num)
        (by norm_num)⟩
  · change side n.h n.s n.s ≤ 0
    have aux := (((Box.val 2).add n.H).mul n.S (by norm_num) (by norm_num)).mul n.S
      (by norm_num) (by norm_num)
    unfold side
    linarith only [aux.1,n.S.2,n.H.1]

namespace Arc
theorem nn (A : Arc) (i : Fin 8) : 0 ≤ A.w i := by
  rw [← A.start]
  exact A.mono.monotone (Fin.zero_le i)
theorem lt (A : Arc) (i : Fin 8) : A.w i < 1 := by
  have hi : A.w i ≤ A.w 7 := A.mono.monotone (by omega)
  linarith only [hi, A.last.2]
end Arc

def point (x y : ℝ) : Plane := !₂[x,y]

def len (p q : Plane) : ℝ := (p 0 - q 0)^2 + (p 1 - q 1)^2

def turn (p q z : Plane) : ℝ :=
  (q 0-p 0)*(z 1-p 1) - (q 1-p 1)*(z 0-p 0)

theorem extP {p q : Plane} (e0 : p 0 = q 0) (e1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact e0
  · exact e1

theorem unit_iff (p : Plane) : ‖p‖ = 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg p) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

theorem dist_sq (p q : Plane) : dist p q ^ 2 = len p q := by
  rw [dist_eq_norm_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs,len]

theorem map0 (p q : Plane) (t : ℝ) : AffineMap.lineMap p q t 0 = (1-t)*p 0 + t*q 0 := by
  rw [AffineMap.lineMap_apply_module]; rfl

theorem map1 (p q : Plane) (t : ℝ) : AffineMap.lineMap p q t 1 = (1-t)*p 1 + t*q 1 := by
  rw [AffineMap.lineMap_apply_module]; rfl

def dotAlong (p q c z : Plane) : ℝ :=
  (q 0-p 0)*(c 0-z 0) + (q 1-p 1)*(c 1-z 1)

theorem split_sq (p q c z : Plane) :
    len p q * dist c z ^ 2 = (turn p q c - turn p q z)^2 + (dotAlong p q c z)^2 := by
  rw [dist_sq]; unfold len turn dotAlong; ring

structure Touch (p q c : Plane) (r : ℝ) : Prop where
  ne : p ≠ q
  rp : 0 < r
  onLeft : 0 ≤ turn p q c
  area : (turn p q c)^2 = len p q * r^2

namespace Touch
variable {p q c : Plane} {r : ℝ}

theorem pos (T : Touch p q c r) : 0 < len p q := by
  rw [← dist_sq]
  exact pow_pos (dist_pos.mpr T.ne) _

theorem support (T : Touch p q c r) {z : Plane} (hz : z ∈ Metric.closedBall c r) :
    0 ≤ turn p q z := by
  have hz' : dist c z ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
  have ss := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ dist_nonneg T.rp.le).mpr hz') T.pos.le
  rw [split_sq, ← T.area] at ss
  by_contra! h
  nlinarith [T.onLeft, sq_nonneg (dotAlong p q c z)]

theorem along (t : ℝ) : turn p q (AffineMap.lineMap p q t) = 0 := by
  unfold turn
  rw [map0, map1]
  ring

theorem distance (T : Touch p q c r) :
    Metric.infDist c (affineSpan ℝ ({p,q} : Set Plane) : Set Plane) = r := by
  let t := dotAlong p q c p / len p q
  let z := AffineMap.lineMap p q t
  have hm : z ∈ affineSpan ℝ ({p,q} : Set Plane) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,rfl⟩
  have proj : dotAlong p q c z = 0 := by
    have pt : t*len p q = dotAlong p q c p := div_mul_cancel₀ _ T.pos.ne'
    unfold z dotAlong
    rw [map0,map1]
    unfold len dotAlong at pt
    linear_combination -pt
  apply le_antisymm
  · apply (Metric.infDist_le_dist_of_mem hm).trans
    apply (sq_le_sq₀ dist_nonneg T.rp.le).mp
    apply le_of_mul_le_mul_left _ T.pos
    rw [split_sq, proj, show turn p q z = 0 from along t, ← T.area]
    simp
  · rw [Metric.le_infDist ⟨z, hm⟩]
    intro x hx
    obtain ⟨v,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    apply (sq_le_sq₀ T.rp.le dist_nonneg).mp
    apply le_of_mul_le_mul_left _ T.pos
    rw [split_sq, along, sub_zero, ← T.area]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Touch

def root (x : ℝ) := Real.sqrt (x*(1-x))

def upper (x : ℝ) := point (1-2*x) (2*root x)

def mirror (p : Plane) := point (p 0) (-p 1)

theorem root_sq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : root x ^ 2 = x*(1-x) :=
  Real.sq_sqrt (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))

theorem upperUnit {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖upper x‖ = 1 := by
  apply (unit_iff _).mpr
  change (1-2*x)^2 + (2*root x)^2 = 1
  linear_combination 4 * root_sq hx

theorem upperMake {x : ℝ} (hx : Constructible x) (i : Fin 2) : Constructible (upper x i) := by
  fin_cases i
  · exact csub co (cmul ct hx)
  · exact cmul ct (csqrt (cmul hx (csub co hx)))

theorem root_nn (x : ℝ) : 0 ≤ root x := Real.sqrt_nonneg _

theorem mirror0 (p : Plane) : mirror p 0 = p 0 := rfl
theorem mirror1 (p : Plane) : mirror p 1 = -p 1 := rfl
theorem mirror_twice (p : Plane) : mirror (mirror p) = p :=
  extP rfl (neg_neg _)
theorem mirrorUnit {p : Plane} (h : ‖p‖ = 1) : ‖mirror p‖ = 1 := by
  apply (unit_iff _).mpr
  rw [mirror0, mirror1, neg_sq]
  exact (unit_iff _).mp h
theorem mirrorMake {p : Plane} (h : ∀ i, Constructible (p i)) (i : Fin 2) :
    Constructible (mirror p i) := by
  fin_cases i
  · exact h 0
  · exact fun K sq => K.neg_mem (h 1 K sq)

theorem turned (p q z : Plane) : turn (mirror q) (mirror p) z = turn p q (mirror z) := by
  unfold turn
  simp only [mirror0, mirror1]
  ring

theorem mirrorTouch {p q c : Plane} {r : ℝ} (T : Touch p q c r) (hc : mirror c = c) :
    Touch (mirror q) (mirror p) c r := by
  constructor
  · intro eq
    have e := congrArg mirror eq
    rw [mirror_twice, mirror_twice] at e
    exact T.ne e.symm
  · exact T.rp
  · rw [turned, hc]; exact T.onLeft
  · rw [turned, hc,T.area]
    unfold len
    simp only [mirror0,mirror1]
    ring

namespace Arc

def m (A : Arc) := Real.sqrt (1 + A.w 1)
def d (A : Arc) := (A.m-1)/(A.m+1)
def c (A : Arc) := point A.d 0
def r (A : Arc) := 2 * Real.sqrt (1-A.w 1) / (A.m+1)
def u (A : Arc) (i : Fin 8) := upper (A.w i)

variable (A : Arc)
theorem wi (i : Fin 8) : A.w i ∈ Set.Icc (0:ℝ) 1 := ⟨A.nn i, (A.lt i).le⟩
theorem u0 (i : Fin 8) : A.u i 0 = 1-2*A.w i := rfl
theorem u1 (i : Fin 8) : A.u i 1 = 2*root (A.w i) := rfl
theorem uy (i : Fin 8) : 0 ≤ A.u i 1 := by rw [u1]; exact mul_nonneg (by norm_num) (root_nn _)
theorem left {i j : Fin 8} (ij : i < j) : A.u j 0 < A.u i 0 := by
  rw [u0,u0]; linarith only [A.mono ij]
theorem unit (i : Fin 8) : ‖A.u i‖ = 1 := upperUnit (A.wi i)
theorem makeU (i : Fin 8) (j : Fin 2) : Constructible (A.u i j) := upperMake (A.make i) j
theorem m_sq : A.m ^ 2 = 1 + A.w 1 := Real.sq_sqrt (add_nonneg zero_le_one (A.nn _))
theorem m_gt : 1 < A.m := by
  have mp : 0 ≤ A.m := Real.sqrt_nonneg _
  nlinarith [A.m_sq, A.first.1]
theorem mMake : Constructible A.m := csqrt (cadd co (A.make _))
theorem cMake (i : Fin 2) : Constructible (A.c i) := by
  fin_cases i
  · exact cdiv (csub A.mMake co) (cadd A.mMake co)
  · exact cz
theorem rMake : Constructible A.r := cdiv (cmul ct (csqrt (csub co (A.make _)))) (cadd A.mMake co)
theorem rp : 0 < A.r := div_pos (mul_pos (by norm_num)
  (Real.sqrt_pos.mpr (sub_pos.mpr (A.lt _)))) (by linarith [A.m_gt])
theorem mirrorC : mirror A.c = A.c := extP rfl (neg_zero : -(0:ℝ) = 0)

end Arc

/-- Factor the biquadratic into the two possible signs of the heights. -/
theorem factorD {x y h m : ℝ} (X : x ∈ Set.Icc (0:ℝ) 1)
    (Y : y ∈ Set.Icc (0:ℝ) 1) (M : m^2 = 1+h) (eq : D h x y = 0) :
    side h x y ^ 2 = (2*m*root x*root y)^2 := by
  simp only [mul_pow, root_sq X, root_sq Y, M]
  unfold D at eq
  unfold side
  linear_combination eq

/- Squared support-line identity, with the positive-height sign. -/
set_option maxHeartbeats 1000000 in
theorem chord {x y z v m h : ℝ} (X : z^2 = x*(1-x)) (Y : v^2 = y*(1-y))
    (M : m^2 = 1+h) (e : side h x y = 2*m*z*v) :
    (((m+1)*y-1)*z + (1-(m+1)*x)*v)^2 = (1-h)*((y-x)^2 + (v-z)^2) := by
  unfold side at e
  linear_combination (v*x-y*z)^2 * M +
    (-h*x*y+h*y^2+4*m*v^2-2*m*v*z+2*m*y^2-2*m*y-2*x*y+x+2*y^2-y) * X +
    (h*x^2-h*x*y-2*m*v*z-2*m*x^2+2*m*x+2*x^2-2*x*y-x+y) * Y -
    ((y-x)^2+(v-z)^2) * e

theorem areaChord {x y m h w : ℝ} (X : x ∈ Set.Icc (0:ℝ) 1)
    (Y : y ∈ Set.Icc (0:ℝ) 1) (M : m^2 = 1+h) (mp : 1 < m)
    (W : w^2 = 1-h) (eq : D h x y = 0) (s : 0 ≤ side h x y) :
    turn (upper x) (upper y) (point ((m-1)/(m+1)) 0) ^ 2 =
      len (upper x) (upper y) * (2*w/(m+1))^2 := by
  have e := (sq_eq_sq₀ s (show 0 ≤ 2*m*root x*root y from mul_nonneg
    (mul_nonneg (by linarith) (root_nn _)) (root_nn _))).mp (factorD X Y M eq)
  have core := chord (root_sq X) (root_sq Y) M e
  have mn : m+1 ≠ 0 := by linarith
  change (((1-2*y)-(1-2*x))*(0-2*root x) -
    (2*root y-2*root x)*((m-1)/(m+1)-(1-2*x)))^2 =
    (((1-2*x)-(1-2*y))^2+(2*root x-2*root y)^2)*(2*w/(m+1))^2
  field_simp
  linear_combination 16 * core - 16 * ((y-x)^2 + (root y-root x)^2) * W

namespace Arc
variable (A : Arc)
theorem area (i : Fin 7) : turn (A.u i.castSucc) (A.u i.succ) A.c ^ 2 =
    len (A.u i.castSucc) (A.u i.succ) * A.r^2 :=
  areaChord (A.wi _) (A.wi _) A.m_sq A.m_gt
    (Real.sq_sqrt (sub_nonneg.mpr (A.lt 1).le)) (A.edge i).1 (A.edge i).2

theorem cap : A.d - A.r = A.u 7 0 := by
  have p : 0 ≤ 2*A.m*root (A.w 7)*root (A.w 7) :=
    mul_nonneg (mul_nonneg (by linarith [A.m_gt]) (root_nn _)) (root_nn _)
  have q := factorD (A.wi 7) (A.wi 7) A.m_sq A.closing.1
  have sign := (sq_eq_sq₀ (neg_nonneg.mpr A.closing.2) p).mp ((neg_sq _).trans q)
  rw [mul_assoc, ← pow_two, root_sq (A.wi 7)] at sign
  unfold side at sign
  have eq : ((A.m+1)*A.w 7-1)^2 = 1-A.w 1 := by
    linear_combination (A.w 7)^2 * A.m_sq + sign
  have ge : 0 ≤ (A.m+1)*A.w 7-1 := by nlinarith [A.m_gt, A.last.1]
  have ne : A.m+1 ≠ 0 := by linarith [A.m_gt]
  rw [u0]
  unfold d r
  rw [← eq, Real.sqrt_sq ge]
  field_simp
  ring

theorem right : A.d + A.r ≤ A.u 0 0 := by
  rw [u0, A.start]
  have q : Real.sqrt (1-A.w 1) ≤ 1 := (Real.sqrt_le_iff).mpr
    ⟨zero_le_one, by linarith [A.nn 1]⟩
  unfold d r
  rw [← add_div, mul_zero, sub_zero, div_le_iff₀ (by linarith [A.m_gt] : 0 < A.m+1)]
  linarith

end Arc

/-- A point on the upper semicircle lies above every chord spanning its abscissa. -/
theorem above {a b z : Plane} (ua : ‖a‖ = 1) (ub : ‖b‖ = 1) (uz : ‖z‖ = 1)
    (h : b 0 ≤ a 0) (k : z 0 ≤ b 0) (p : 0 ≤ b 1) :
    0 ≤ turn a b z := by
  let L := a 0 - z 0
  let X := b 0 - z 0
  let Y := a 0 - b 0
  have ident : (L*b 1)^2 - (X*a 1 + Y*z 1)^2 = X*Y*len a z := by
    unfold len L X Y
    linear_combination (a 0-z 0)^2 * (unit_iff b).mp ub -
      (a 0-z 0)*(b 0-z 0) * (unit_iff a).mp ua -
      (a 0-z 0)*(a 0-b 0) * (unit_iff z).mp uz
  have pos : 0 ≤ L*b 1 := mul_nonneg (sub_nonneg.mpr (k.trans h)) p
  have rhs : 0 ≤ X*Y*len a z := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h))
    (by unfold len; positivity)
  have le : X*a 1+Y*z 1 ≤ L*b 1 := by nlinarith only [ident,pos,rhs]
  unfold turn
  unfold X Y L at le
  linarith only [le]

theorem turn_cycle (a b z : Plane) : turn a b z = turn z a b := by unfold turn; ring

theorem middle {a b c x y : Plane} (t : ℝ)
    (e0 : c 0 = (1-t)*x 0 + t*y 0) (e1 : c 1 = (1-t)*x 1 + t*y 1) :
    turn a b c = (1-t)*turn a b x + t*turn a b y := by
  unfold turn; rw [e0,e1]; ring

theorem segmentTurn {a b x y c : Plane} (hx : 0 ≤ turn a b x) (hy : 0 ≤ turn a b y)
    (lt : x 0 < y 0) (hl : x 0 ≤ c 0) (hu : c 0 ≤ y 0)
    (hxc : x 1 = c 1) (hyc : y 1 = c 1) : 0 ≤ turn a b c := by
  let t := (c 0-x 0)/(y 0-x 0)
  have h : 0 < y 0-x 0 := sub_pos.mpr lt
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) h.le
  have t1 : t ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have e0 : c 0 = (1-t)*x 0+t*y 0 := by unfold t; field_simp; ring
  have e1 : c 1 = (1-t)*x 1+t*y 1 := by rw [hxc,hyc]; ring
  rw [middle t e0 e1]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr t1) hx) (mul_nonneg t0 hy)

namespace Arc
variable (A : Arc)
theorem atZero : A.u 0 1 = 0 := by rw [u1,A.start]; simp [root]

theorem vertex (i : Fin 7) (j : Fin 8) {z : Plane}
    (hz : ‖z‖ = 1) (ex : z 0 = A.u j 0) :
    0 ≤ turn (A.u i.castSucc) (A.u i.succ) z := by
  have ij := A.left (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
  rcases le_or_gt j i.castSucc with h|h
  · rw [turn_cycle]
    have hx : A.u i.castSucc 0 ≤ z 0 := by
      rw [ex,u0,u0]
      linarith only [A.mono.monotone h]
    exact above hz (A.unit _) (A.unit _) hx ij.le (A.uy _)
  · have hx : z 0 ≤ A.u i.succ 0 := by
      rw [ex,u0,u0]
      linarith only [A.mono.monotone (show i.succ ≤ j from h)]
    exact above (A.unit _) (A.unit _) hz ij.le hx (A.uy _)

theorem centerLeft (i : Fin 7) : 0 ≤ turn (A.u i.castSucc) (A.u i.succ) A.c := by
  have hR := A.vertex i 0 (A.unit 0) rfl
  have hu := A.vertex i 7 (A.unit 7) rfl
  have hl := A.vertex i 7 (mirrorUnit (A.unit 7)) rfl
  let x := point (A.u 7 0) 0
  have hx : 0 ≤ turn (A.u i.castSucc) (A.u i.succ) x := by
    have e : turn (A.u i.castSucc) (A.u i.succ) x =
        (1-1/2)*turn (A.u i.castSucc) (A.u i.succ) (A.u 7) +
          (1/2)*turn (A.u i.castSucc) (A.u i.succ) (mirror (A.u 7)) := by
      apply middle
      · change A.u 7 0 = (1-1/2)*A.u 7 0 + 1/2*A.u 7 0; ring
      · change (0:ℝ) = (1-1/2)*A.u 7 1 + 1/2*(-A.u 7 1); ring
    linarith only [e,hu,hl]
  apply segmentTurn hx hR (A.left (show (0:Fin 8) < 7 by decide))
  · change A.u 7 0 ≤ A.d
    linarith only [A.cap,A.rp]
  · change A.d ≤ A.u 0 0
    linarith only [A.right,A.rp]
  · rfl
  · exact A.atZero

theorem touch (i : Fin 7) : Touch (A.u i.castSucc) (A.u i.succ) A.c A.r := by
  refine ⟨?_, A.rp, A.centerLeft i, A.area i⟩
  intro e
  exact (A.left (show i.castSucc < i.succ from Nat.lt_succ_self i.val)).ne (congrArg (fun p : Plane => p 0) e.symm)
end Arc

namespace Arc
variable (A : Arc)

theorem positive {i : Fin 8} (hi : 0 < i) : 0 < A.u i 1 := by
  rw [u1]
  have hp : 0 < A.w i := by rw [← A.start]; exact A.mono hi
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr (A.lt i))))

theorem vertical (z : Plane) :
    turn (A.u 7) (mirror (A.u 7)) z = 2*A.u 7 1*(z 0-A.u 7 0) := by
  unfold turn; rw [mirror0,mirror1]; ring

theorem lastTouch : Touch (A.u 7) (mirror (A.u 7)) A.c A.r := by
  have p := A.positive (show (0:Fin 8) < 7 by decide)
  have gap : A.c 0-A.u 7 0 = A.r := by
    change A.d-A.u 7 0 = A.r; linarith only [A.cap]
  constructor
  · intro e
    have w : A.u 7 1 = -A.u 7 1 := congrArg (fun y : Plane => y 1) e
    linarith
  · exact A.rp
  · rw [A.vertical,gap]
    exact mul_nonneg (mul_nonneg (by norm_num) p.le) A.rp.le
  · rw [A.vertical,gap]
    unfold len; rw [mirror0,mirror1]; ring

theorem notRegular : dist (A.u 0) (A.u 1) ≠ dist (A.u 7) (mirror (A.u 7)) := by
  have f : len (A.u 0) (A.u 1) = 4*A.w 1 := by
    unfold len
    rw [A.u0 0,A.start,A.atZero,u0,u1]
    linear_combination 4 * root_sq (A.wi 1)
  have g : len (A.u 7) (mirror (A.u 7)) = 16*A.w 7*(1-A.w 7) := by
    unfold len
    rw [mirror0,mirror1,A.u1]
    linear_combination 16 * root_sq (A.wi 7)
  intro e
  have v := congrArg (fun z : ℝ => z^2) e
  change dist (A.u 0) (A.u 1) ^ 2 = dist (A.u 7) (mirror (A.u 7)) ^ 2 at v
  rw [dist_sq,dist_sq,f,g] at v
  nlinarith only [v,A.first.2,A.last.1,A.last.2,
    mul_nonneg (sub_nonneg.mpr A.last.1) (sub_nonneg.mpr A.last.2)]

def index (i : Fin 15) : Fin 8 := if h : i.val ≤ 7 then ⟨i.val, by omega⟩ else
  ⟨15-i.val,by omega⟩

def poly (i : Fin 15) : Plane :=
  if i.val ≤ 7 then A.u (index i) else mirror (A.u (index i))

theorem xpoly (i : Fin 15) : A.poly i 0 = A.u (index i) 0 := by
  unfold poly; split <;> rfl

theorem injective : Function.Injective A.poly := by
  intro i j e
  have ex : A.poly i 0 = A.poly j 0 := congrArg (fun z : Plane => z 0) e
  rw [A.xpoly,A.xpoly,u0,u0] at ex
  have ei : index i = index j := A.mono.injective (by linarith only [ex])
  have ey : A.poly i 1 = A.poly j 1 := congrArg (fun z : Plane => z 1) e
  unfold poly at ey
  apply Fin.ext
  by_cases hi : i.val ≤ 7 <;> by_cases hj : j.val ≤ 7
  · have eq := congrArg Fin.val ei
    simp only [index,dif_pos hi,dif_pos hj] at eq
    exact eq
  · rw [if_pos hi, if_neg hj, mirror1] at ey
    have pos : 0 < index j := by
      unfold index; rw [dif_neg hj]
      change 0 < 15-j.val; omega
    linarith only [A.uy (index i), A.positive pos,ey]
  · rw [if_neg hi,if_pos hj,mirror1] at ey
    have pos : 0 < index i := by
      unfold index; rw [dif_neg hi]
      change 0 < 15-i.val; omega
    linarith only [A.uy (index j), A.positive pos,ey]
  · have eq := congrArg Fin.val ei
    simp only [index,dif_neg hi,dif_neg hj] at eq
    omega

theorem polyUnit (i : Fin 15) : ‖A.poly i‖ = 1 := by
  unfold poly; split
  · exact A.unit _
  · exact mirrorUnit (A.unit _)

theorem polyMake (i : Fin 15) (j : Fin 2) : Constructible (A.poly i j) := by
  unfold poly; split
  · exact A.makeU _ _
  · exact mirrorMake (A.makeU _) _

theorem mirrorStart : mirror (A.u 0) = A.u 0 := by
  refine extP ?_ ?_
  · rfl
  rw [mirror1,A.atZero,neg_zero]

end Arc

/-- Fill a vertical segment, allowing coincident endpoints. -/
theorem verticalMem {S : Set Plane} (conv : Convex ℝ S) {a b z : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (ax : a 0 = z 0) (bx : b 0 = z 0)
    (lo : a 1 ≤ z 1) (hi : z 1 ≤ b 1) : z ∈ S := by
  rcases (lo.trans hi).eq_or_lt with eq|lt
  · have e : a = z := extP ax (by linarith only [eq,lo,hi])
    rwa [← e]
  let t := (z 1-a 1)/(b 1-a 1)
  have h : 0 < b 1-a 1 := sub_pos.mpr lt
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) h.le
  have t1 : t ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have e : AffineMap.lineMap a b t = z := by
    apply extP
    · rw [map0,ax,bx]; ring
    · rw [map1]; unfold t; field_simp; ring
  rw [← e]
  exact conv.lineMap_mem ha hb ⟨t0,t1⟩

/-- A vertical slice between a chord and its reflection belongs to the hull. -/
theorem slice {S : Set Plane} (conv : Convex ℝ S) {a b z : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (la : mirror a ∈ S) (lb : mirror b ∈ S)
    (ord : b 0 < a 0) (lo : b 0 ≤ z 0) (hi : z 0 ≤ a 0)
    (top : 0 ≤ turn a b z) (bot : 0 ≤ turn (mirror b) (mirror a) z) : z ∈ S := by
  let t := (a 0-z 0)/(a 0-b 0)
  have h : 0 < a 0-b 0 := sub_pos.mpr ord
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) h.le
  have t1 : t ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  let u := AffineMap.lineMap a b t
  let v := AffineMap.lineMap (mirror a) (mirror b) t
  have ux : u 0 = z 0 := by
    unfold u; rw [map0]; unfold t; field_simp; ring
  have vx : v 0 = z 0 := by
    unfold v; rw [map0,mirror0,mirror0]
    exact (map0 _ _ _).symm.trans ux
  apply verticalMem conv (conv.lineMap_mem la lb ⟨t0,t1⟩) (conv.lineMap_mem ha hb ⟨t0,t1⟩) vx ux
  · have e : turn (mirror b) (mirror a) v = 0 := by
      rw [turn_cycle,turn_cycle]
      unfold v turn
      rw [map0,map1]
      ring
    have p : turn (mirror b) (mirror a) z = (a 0-b 0)*(z 1-v 1) := by
      unfold turn at e ⊢
      rw [vx] at e
      simp only [mirror0] at e ⊢
      linear_combination e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (p ▸ bot) h)
  · have e : turn a b u = 0 := Touch.along t
    have p : turn a b z = (a 0-b 0)*(u 1-z 1) := by
      unfold turn at e ⊢
      rw [ux] at e
      linear_combination e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (p ▸ top) h)

theorem abs_x {c z : Plane} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ Metric.closedBall c r) : |z 0-c 0| ≤ r := by
  have h := (sq_le_sq₀ dist_nonneg hr.le).mpr (Metric.mem_closedBall.mp hz)
  rw [dist_sq] at h
  unfold len at h
  apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
  rw [sq_abs]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h

namespace Arc
variable (A : Arc)

def Good (p q : Plane) : Prop := Touch p q A.c A.r ∧ ∀ j, 0 ≤ turn p q (A.poly j)

theorem goodUpper (i : Fin 7) : A.Good (A.u i.castSucc) (A.u i.succ) :=
  ⟨A.touch i, fun j => A.vertex i (index j) (A.polyUnit j) (A.xpoly j)⟩

theorem goodLower (i : Fin 7) : A.Good (mirror (A.u i.succ)) (mirror (A.u i.castSucc)) := by
  refine ⟨mirrorTouch (A.touch i) A.mirrorC, fun j => ?_⟩
  rw [turned]
  exact A.vertex i (index j) (mirrorUnit (A.polyUnit j)) (A.xpoly j)

theorem goodLast : A.Good (A.u 7) (mirror (A.u 7)) := by
  refine ⟨A.lastTouch, fun j => ?_⟩
  rw [A.vertical, A.xpoly]
  apply mul_nonneg (mul_nonneg (by norm_num) (A.uy _))
  apply sub_nonneg.mpr
  rw [A.u0,A.u0]
  linarith only [A.mono.monotone (show index j ≤ 7 by omega)]

theorem allGood (i : Fin 15) : A.Good (A.poly i) (A.poly (i+1)) := by
  fin_cases i
  · exact A.goodUpper 0
  · exact A.goodUpper 1
  · exact A.goodUpper 2
  · exact A.goodUpper 3
  · exact A.goodUpper 4
  · exact A.goodUpper 5
  · exact A.goodUpper 6
  · exact A.goodLast
  · exact A.goodLower 6
  · exact A.goodLower 5
  · exact A.goodLower 4
  · exact A.goodLower 3
  · exact A.goodLower 2
  · exact A.goodLower 1
  · have z := A.goodLower 0
    change A.Good (mirror (A.u 1)) (mirror (A.u 0)) at z
    rw [A.mirrorStart] at z
    exact z

theorem members (i : Fin 8) :
    A.u i ∈ convexHull ℝ (Set.range A.poly) ∧
    mirror (A.u i) ∈ convexHull ℝ (Set.range A.poly) := by
  constructor <;> apply subset_convexHull
  · refine ⟨⟨i.val,by omega⟩,?_⟩
    have h : i.val ≤ 7 := by omega
    unfold poly
    rw [if_pos h]
    congr 1
    unfold index
    rw [dif_pos h]
  · by_cases hi : i = 0
    · rw [hi, A.mirrorStart]
      exact ⟨0,rfl⟩
    have ht : 0 < i.val := by omega
    have h : ¬ 15-i.val ≤ 7 := by omega
    refine ⟨⟨15-i.val,by omega⟩,?_⟩
    unfold poly
    rw [if_neg h]
    congr 2
    apply Fin.ext
    unfold index
    rw [dif_neg h]
    change 15 - (15 - i.val) = i.val
    omega

end Arc

namespace Arc
variable (A : Arc)

theorem locate {x : ℝ} (lo : A.u 7 0 ≤ x) (hi : x ≤ A.u 0 0) :
    ∃ i : Fin 7, A.u i.succ 0 ≤ x ∧ x ≤ A.u i.castSucc 0 := by
  by_cases h1 : A.u 1 0 ≤ x
  · exact ⟨0,h1,hi⟩
  by_cases h2 : A.u 2 0 ≤ x
  · exact ⟨1,h2,(not_le.mp h1).le⟩
  by_cases h3 : A.u 3 0 ≤ x
  · exact ⟨2,h3,(not_le.mp h2).le⟩
  by_cases h4 : A.u 4 0 ≤ x
  · exact ⟨3,h4,(not_le.mp h3).le⟩
  by_cases h5 : A.u 5 0 ≤ x
  · exact ⟨4,h5,(not_le.mp h4).le⟩
  by_cases h6 : A.u 6 0 ≤ x
  · exact ⟨5,h6,(not_le.mp h5).le⟩
  exact ⟨6,lo,(not_le.mp h6).le⟩

theorem contains : Metric.closedBall A.c A.r ⊆ convexHull ℝ (Set.range A.poly) := by
  intro z hz
  have h := abs_le.mp (abs_x A.rp hz)
  change -A.r ≤ z 0-A.d ∧ z 0-A.d ≤ A.r at h
  obtain ⟨i,hl,hu⟩ := A.locate (x := z 0) (by linarith only [h.1,A.cap])
    (by linarith only [h.2,A.right])
  exact slice (convex_convexHull _ _)
    (A.members i.castSucc).1 (A.members i.succ).1
    (A.members i.castSucc).2 (A.members i.succ).2
    (A.left (show i.castSucc < i.succ from Nat.lt_succ_self i.val)) hl hu
    ((A.touch i).support hz) ((A.goodLower i).1.support hz)

end Arc

theorem result :
    ∃ (p : Fin 15 → Plane) (c : Plane) (r : ℝ),
      Function.Injective p ∧
      (∀ i, ‖p i‖ = 1) ∧
      (∀ i j, 0 ≤ cross (p (i + 1) - p i) (p j - p i)) ∧
      (∀ i k, Constructible (p i k)) ∧ (∀ k, Constructible (c k)) ∧ Constructible r ∧
      0 < r ∧ Metric.closedBall c r ⊆ convexHull ℝ (Set.range p) ∧
      (∀ i, Metric.infDist c (affineSpan ℝ ({p i, p (i + 1)} : Set Plane) : Set Plane) = r) ∧
      ∃ i j, dist (p i) (p (i + 1)) ≠ dist (p j) (p (j + 1)) := by
  obtain ⟨A⟩ := giveArc
  exact ⟨A.poly,A.c,A.r,A.injective,A.polyUnit,
    fun i j => (A.allGood i).2 j,A.polyMake,A.cMake,A.rMake,A.rp,A.contains,
    fun i => (A.allGood i).1.distance,0,7,A.notRegular⟩

end

end BicentricFifteen

theorem OMA.solution : type_of% @OMA.S_mo_386051.main :=
  BicentricFifteen.result

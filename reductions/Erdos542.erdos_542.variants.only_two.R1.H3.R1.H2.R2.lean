import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nine quotient bands for the Erdős 542 reciprocal-sum conjecture

We give a divisor cover for every LCM-free family whose members exceed both
the square root of the threshold and one tenth of the threshold. In particular,
above threshold 90 the relative cutoff alone suffices. For thresholds at least
1200 the same argument gives the uniform bound 999/1000.

Each integer in the upper half has baseline weight 1/m. The extra weights
depend on its size and its residue modulo 2, 4, 6, 7, or 12. The factor at
multiples of six is lower at multiples of twelve: the quotient-six row then
also receives the quotient-four surcharge. An odd quotient-three anchor
is paid via its odd triple; an even one uses the existing even surcharge.
These two savings keep the total below one, including quotient seven. The same weights also pay quotients eight and nine.

The analytic budget is bounded by seven logarithmic progression bounds.
Small thresholds are covered by rounded integer bounds, with five separate
upper-half weight certificates. No finite search over admissible families is
needed. The multiple-counting bridge uses the merged work of the preceding
Erdős 542 reductions. Compare the earlier quotient-five cutoff in PR #240059.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2

open Finset Erdos542
open scoped BigOperators

private abbrev gate (n m d r s t : ℕ) : Prop :=
  m % d = r ∧ s*n < t*m ∧ n < (m / (if r = 3 then 3 else if d = 12 then 6 else d))^2

private def c (n m : ℕ) : ℕ :=
  180 + (if gate n m 2 0 2 3 then 180 else 0) +
    (if gate n m 6 3 3 4 then 90 else 0) +
    (if gate n m 4 0 4 5 then 120 else 0) +
    (if gate n m 12 6 6 7 then 234 else 0) +
    (if gate n m 12 0 6 7 then 114 else 0) +
    (if gate n m 7 0 7 8 then 93 else 0)

private def w (n m : ℕ) : ℚ := (c n m : ℚ) / 180 / m

private theorem w_nonneg (n m : ℕ) : 0 ≤ w n m := by unfold w; positivity

private theorem square_gate {n a m p : ℕ} (h : n < a*a) (hp : 0 < p) (hm : p*a ≤ m) :
    n < (m / p)^2 := by
  have ha := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hm : a*p ≤ m)
  rw [pow_two]
  exact h.trans_le (Nat.mul_le_mul ha ha)

private def row : ℕ → ℕ → ℕ
  | 2, 2 => 360
  | 3, 3 => 270
  | 4, 4 => 480
  | 5, 4 => 360
  | 6, 6 => 594
  | 7, 6 => 360
  | 7, 7 => 273
  | 8, 6 => 360
  | 8, 8 => 480
  | 9, 8 => 480
  | 9, 9 => 270
  | _, _ => 180

private theorem row_total : ∀ q ∈ Icc 1 9,
    (180 : ℚ) ≤ ∑ j ∈ Ioc (q/2) q, (row q j : ℚ) / j := by decide +kernel

private theorem row_le {n a q j : ℕ} (hs : n < a*a)
    (hq : q ∈ Icc 1 9) (hlo : q*a ≤ n) (hhi : n < (q+1)*a)
    (hj : j ∈ Ioc (q/2) q) :
    row q j ≤ c n (j*a) := by
  simp only [mem_Icc] at hq
  simp only [mem_Ioc] at hj
  obtain ⟨hl,hu⟩ := hq
  obtain ⟨jl,ju⟩ := hj
  interval_cases q <;> norm_num at jl ju hlo hhi <;> interval_cases j
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (2*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2]; omega
  ·
    simp only [row, c]; omega
  ·
    by_cases h : a % 2 = 0
    · have h2 : gate n (3*a) 2 0 2 3 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)⟩
      simp only [row, c, if_pos h2]; omega
    · have h3 : gate n (3*a) 6 3 3 4 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 3) (by norm_num <;> omega)⟩
      simp only [row, c, if_pos h3]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (4*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    have hg4 : gate n (4*a) 4 0 4 5 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 4) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2, if_pos hg4]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (4*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2]; omega
  ·
    simp only [row, c]; omega
  ·
    simp only [row, c]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (6*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    by_cases h : a % 2 = 0
    · have h4 : gate n (6*a) 4 0 4 5 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 4) (by norm_num <;> omega)⟩
      have h6 : gate n (6*a) 12 0 6 7 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 6) (by norm_num <;> omega)⟩
      simp only [row, c, if_pos hg2, if_pos h4, if_pos h6]; omega
    · have h6 : gate n (6*a) 12 6 6 7 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 6) (by norm_num <;> omega)⟩
      simp only [row, c, if_pos hg2, if_pos h6]; omega
  ·
    simp only [row, c]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (6*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2]; omega
  ·
    have hg7 : gate n (7*a) 7 0 7 8 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 7) (by norm_num <;> omega)
    simp only [row, c, if_pos hg7]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (6*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (8*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    have hg4 : gate n (8*a) 4 0 4 5 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 4) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2, if_pos hg4]; omega
  ·
    simp only [row, c]; omega
  ·
    simp only [row, c]; omega
  ·
    simp only [row, c]; omega
  ·
    have hg2 : gate n (8*a) 2 0 2 3 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)
    have hg4 : gate n (8*a) 4 0 4 5 := by
      refine ⟨by omega, by omega, ?_⟩
      exact square_gate hs (by decide : 0 < 4) (by norm_num <;> omega)
    simp only [row, c, if_pos hg2, if_pos hg4]; omega
  ·
    by_cases h : a % 2 = 0
    · have h2 : gate n (9*a) 2 0 2 3 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 2) (by norm_num <;> omega)⟩
      simp only [row, c, if_pos h2]; omega
    · have h3 : gate n (9*a) 6 3 3 4 := by
        exact ⟨by omega, by omega, square_gate hs (by decide : 0 < 3) (by norm_num <;> omega)⟩
      simp only [row, c, if_pos h3]; omega

private theorem sum_bound_of_cover {n : ℕ} {A : Finset ℕ} {W : ℕ → ℚ}
    (hA : IsLcmFree n A) (hnon : ∀ m ∈ Ioc (n/2) n, 0 ≤ W m)
    (hcover : ∀ a ∈ A, (1 : ℚ)/a ≤ ∑ m ∈ (Ioc (n/2) n).filter (a ∣ ·), W m) :
    ∑ a ∈ A, (1 : ℚ)/a ≤ ∑ m ∈ Ioc (n/2) n, W m := by
  calc
    _ ≤ ∑ a ∈ A, ∑ m ∈ Ioc (n/2) n, if a ∣ m then W m else 0 :=
      sum_le_sum (fun a ha => by simpa only [sum_filter] using hcover a ha)
    _ = ∑ m ∈ Ioc (n/2) n, ∑ a ∈ A, if a ∣ m then W m else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro m hm
      have hcard : (A.filter (· ∣ m)).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha, ha'⟩ := mem_filter.mp ha
        obtain ⟨hb, hb'⟩ := mem_filter.mp hb
        by_contra hne
        have hmp : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
        exact (not_lt_of_ge ((Nat.le_of_dvd hmp (Nat.lcm_dvd ha' hb')).trans
          (mem_Ioc.mp hm).2)) (hA.2 ha hb hne)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (hnon m hm) (by exact_mod_cast hcard)

private theorem covers {n a : ℕ} (ha : 0 < a) (han : a ≤ n)
    (hs : n < a*a) (h9 : n < 10*a) :
    (1 : ℚ)/a ≤ ∑ m ∈ (Ioc (n/2) n).filter (a ∣ ·), w n m := by
  let q := n / a
  have hq : q ∈ Icc 1 9 := by
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr (by simpa), ?_⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr h9)
  have hlo : q*a ≤ n := Nat.div_mul_le_self _ _
  have hhi : n < (q+1)*a := by
    apply (Nat.div_lt_iff_lt_mul ha).mp
    exact Nat.lt_succ_self _
  have hf (j : ℕ) (hj : j ∈ Ioc (q/2) q) : j*a ∈ (Ioc (n/2) n).filter (a ∣ ·) := by
    obtain ⟨jlo,jhi⟩ := mem_Ioc.mp hj
    have hqj : q+1 ≤ 2*j := by omega
    have ht : n < 2*(j*a) := by
      calc
        n < (q+1)*a := hhi
        _ ≤ (2*j)*a := Nat.mul_le_mul_right _ hqj
        _ = 2*(j*a) := Nat.mul_assoc ..
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (Nat.mul_le_mul_right _ jhi).trans hlo⟩,
      dvd_mul_left a j⟩
  have hinj : Set.InjOn (fun j : ℕ => j*a) (Ioc (q/2) q : Finset ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ha h
  have hsum : (180 : ℚ) ≤ ∑ j ∈ Ioc (q/2) q, (c n (j*a) : ℚ) / j :=
    (row_total q hq).trans (sum_le_sum (fun j hj => by
      exact div_le_div_of_nonneg_right (by exact_mod_cast row_le hs hq hlo hhi hj) (by positivity)))
  have hp : (0 : ℚ) < 180*a := by positivity
  calc
    (1 : ℚ)/a = 180/(180*a) := by field_simp
    _ ≤ (∑ j ∈ Ioc (q/2) q, (c n (j*a) : ℚ)/j) / (180*a) :=
      div_le_div_of_nonneg_right hsum hp.le
    _ = ∑ m ∈ (Ioc (q/2) q).image (fun j => j*a), w n m := by
      rw [sum_image hinj, sum_div]
      apply sum_congr rfl
      intro j hj
      have hj' : 0 < j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
      unfold w
      push_cast
      field_simp
    _ ≤ ∑ m ∈ (Ioc (n/2) n).filter (a ∣ ·), w n m :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (fun m _ _ => w_nonneg n m)


private def band (n d r s t : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun m => m % d = r % d ∧ s*n < t*m

private theorem ap_log_aux {d r l : ℕ} (hd : 0 < d) (hr : 0 < r) :
    ∀ h, l ≤ h →
    ∑ j ∈ Ioc l h, (1 : ℝ) / (d*j+r : ℕ) ≤
      (Real.log (d*h+r : ℕ) - Real.log (d*l+r : ℕ))/d := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk]
    let x : ℝ := d*k+r
    let y : ℝ := d*(k+1)+r
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < y := by dsimp [y]; positivity
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have he : y - x = d := by dsimp [x,y]; ring
    have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hl
    have ht : (d : ℝ)/y ≤ Real.log y - Real.log x := by
      have hh' : x/y - 1 = -(d/y) := by
        field_simp
        linarith
      rw [hh'] at hl
      linarith
    have ht' : 1/y ≤ (Real.log y - Real.log x)/d := by
      apply (le_div_iff₀ hd').mpr
      calc
        (1/y)*d = d/y := by ring
        _ ≤ _ := ht
    push_cast at ih ⊢
    change _ + 1/y ≤ _
    change _ ≤ (Real.log x - Real.log (d*l+r))/d at ih
    change _ ≤ (Real.log y - Real.log (d*l+r))/d
    calc
      _ ≤ _ + _ := add_le_add ih ht'
      _ = _ := by ring

private theorem apBound {n d r s t : ℕ} (hd : 0 < d) (hr : 0 < r)
    (ht : 0 < t) (hnr : r ≤ n) (hsub : t*r ≤ s*n) (hn : 1200 ≤ n)
    (hst : s ≤ t) (hbase : (d : ℝ)*t < s*1200) :
    ∑ m ∈ band n d r s t, (1 : ℝ)/m ≤
      Real.log ((1200*t : ℝ)/(1200*s - d*t))/d := by
  let l := (s*n - t*r) / (t*d)
  let h := (n-r)/d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hn' : (1200 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 1200*s-d*t := by linarith
  have H (m : ℕ) (hm : m ∈ band n d r s t) :
      ∃ j ∈ Ioc l h, m = d*j+r := by
    obtain ⟨hb, hmod, hineq⟩ := mem_filter.mp hm
    have hmle := (mem_Icc.mp hb).2
    have hrm : r ≤ m := by
      by_contra! h
      have hbad := Nat.mul_le_mul_left t h.le
      omega
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hrm).mp (show r ≡ m [MOD d] from hmod.symm)
    have he : m = d*j+r := by omega
    have hjU : j ≤ h := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm, ← hj]
      exact Nat.sub_le_sub_right hmle r
    have hjL : l < j := by
      apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos ht hd)).mpr
      rw [Nat.mul_comm j, Nat.mul_assoc]
      have hcalc : t*(d*j) + t*r = t*m := by rw [he,Nat.mul_add]
      omega
    exact ⟨j,mem_Ioc.mpr ⟨hjL,hjU⟩,he⟩
  by_cases hem : (band n d r s t).Nonempty
  · obtain ⟨m,hm⟩ := hem
    obtain ⟨j,hj,hje⟩ := H m hm
    have hlh : l ≤ h := ((mem_Ioc.mp hj).1.le).trans (mem_Ioc.mp hj).2
    have hsubband : band n d r s t ⊆ (Ioc l h).image (fun j => d*j+r) := by
      intro m hm
      obtain ⟨j,hj,he⟩ := H m hm
      exact mem_image.mpr ⟨j,hj,he.symm⟩
    have hinj : Set.InjOn (fun j : ℕ => d*j+r) (Ioc l h : Finset ℕ) := by
      intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel he)
    have hup : d*h+r ≤ n := by
      have he := Nat.mul_div_le (n-r) d
      change d*((n-r)/d)+r ≤ n
      omega
    have hlowN : s*n < t*(d*(l+1)+r) := by
      have hlt : s*n-t*r < (t*d)*(l+1) :=
        by simpa only [Nat.mul_comm] using
          (Nat.div_lt_iff_lt_mul (Nat.mul_pos ht hd)).mp (Nat.lt_succ_self l)
      rw [Nat.mul_assoc] at hlt
      rw [Nat.mul_add]
      omega
    have hlow : (s:ℝ)*n/t-d < d*l+r := by
      have hk : (s:ℝ)*n < t*(d*(l+1)+r) := by exact_mod_cast hlowN
      apply (sub_lt_iff_lt_add).2
      apply (div_lt_iff₀ ht').2
      nlinarith
    have hden : 0 < (s:ℝ)*n/t-d := by
      have hs' : (0:ℝ) ≤ s := by positivity
      have hlarge := mul_le_mul_of_nonneg_left hn' hs'
      apply (lt_sub_iff_add_lt).2
      simp only [zero_add]
      exact (lt_div_iff₀ ht').2 (hbase.trans_le (by nlinarith))
    have hX : (0:ℝ) < (d*h+r : ℕ) := by positivity
    have hY : (0:ℝ) < (d*l+r : ℕ) := by positivity
    have hQ : (0:ℝ) < 1200*t/(1200*s-d*t) := by positivity
    have hle : ((d*h+r : ℕ) : ℝ)/(d*l+r : ℕ) ≤ 1200*t/(1200*s-d*t) := by
      calc
        _ ≤ (n:ℝ)/((s:ℝ)*n/t-d) := (div_le_div_of_nonneg_right (by exact_mod_cast hup : ((d*h+r : ℕ):ℝ) ≤ n) hY.le).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hden (by push_cast; exact hlow.le))
        _ ≤ _ := by
          apply (div_le_div_iff₀ hden hpos).2
          have hdif : 0 ≤ (n-1200 : ℝ)*d*t := by positivity
          have hEq : 1200*(t:ℝ)*((s:ℝ)*n/t-d) = 1200*((s:ℝ)*n-d*t) := by
            field_simp
          rw [hEq]
          nlinarith
    calc
      _ ≤ ∑ m ∈ (Ioc l h).image (fun j => d*j+r), (1:ℝ)/m :=
        sum_le_sum_of_subset_of_nonneg hsubband (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Ioc l h, (1:ℝ)/(d*j+r : ℕ) := sum_image hinj
      _ ≤ (Real.log (d*h+r : ℕ) - Real.log (d*l+r : ℕ))/d := ap_log_aux hd hr h hlh
      _ = Real.log (((d*h+r : ℕ):ℝ)/(d*l+r : ℕ))/d := by rw [Real.log_div hX.ne' hY.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (Real.log_le_log (div_pos hX hY) hle) hd'.le
  · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty]
    have hrat : (1:ℝ) ≤ 1200*t/(1200*s - d*t) := by
      apply (le_div_iff₀ hpos).2
      have hn := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t by exact_mod_cast hst) (by norm_num : (0 : ℝ) ≤ 1200)
      linarith [mul_nonneg hd'.le ht'.le]
    exact div_nonneg (Real.log_nonneg hrat) hd'.le

private def charge (n m d r s t v : ℕ) : ℚ :=
  if m ∈ band n d r s t then (v:ℚ)/180/m else 0

private theorem charge_nonneg (n m d r s t v : ℕ) : 0 ≤ charge n m d r s t v := by
  unfold charge
  split <;> positivity

private theorem gate_le {n m d r s t v : ℕ} (hm : m ∈ Ioc (n/2) n) :
    ((if gate n m d (r%d) s t then v else 0 : ℕ):ℚ)/180/m ≤ charge n m d r s t v := by
  by_cases hg : gate n m d (r%d) s t
  · have H : m ∈ band n d r s t := by
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega, (mem_Ioc.mp hm).2⟩,
        hg.1,hg.2.1⟩
    rw [if_pos hg]
    simp [charge,H]
  · simpa only [if_neg hg,Nat.cast_zero,zero_div] using charge_nonneg n m d r s t v

private theorem charge_sum (n d r s t v : ℕ) :
    ∑ m ∈ Icc 1 n, charge n m d r s t v =
      (v:ℚ)/180 * ∑ m ∈ band n d r s t, (1:ℚ)/m := by
  unfold charge
  rw [mul_sum, ← sum_filter]
  apply sum_congr
  · ext m
    simp only [band,mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1,h⟩⟩
  · intro m _
    ring

private theorem bound_by_bands (n : ℕ) :
    (∑ m ∈ Ioc (n/2) n, w n m) ≤
      ∑ m ∈ band n 1 1 1 2, (1:ℚ)/m +
      ∑ m ∈ band n 2 2 2 3, (1:ℚ)/m +
      (1/2:ℚ) * (∑ m ∈ band n 6 3 3 4, (1:ℚ)/m) +
      (2/3:ℚ) * (∑ m ∈ band n 4 4 4 5, (1:ℚ)/m) +
      (13/10:ℚ) * (∑ m ∈ band n 12 6 6 7, (1:ℚ)/m) +
      (19/30:ℚ) * (∑ m ∈ band n 12 12 6 7, (1:ℚ)/m) +
      (31/60:ℚ) * (∑ m ∈ band n 7 7 7 8, (1:ℚ)/m) := by
  let f : ℕ → ℚ := fun m => charge n m 1 1 1 2 180 + charge n m 2 2 2 3 180 +
      charge n m 6 3 3 4 90 + charge n m 4 4 4 5 120 + charge n m 12 6 6 7 234 +
      charge n m 12 12 6 7 114 + charge n m 7 7 7 8 93
  calc
    _ ≤ ∑ m ∈ Ioc (n/2) n, f m := by
      apply sum_le_sum
      intro m hm
      have hb : m ∈ band n 1 1 1 2 := by
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hhi⟩, ?_⟩
        simp
        omega
      have hb' : (180:ℚ)/180/m = charge n m 1 1 1 2 180 := by
        simp [charge,hb]
      have h2 := gate_le (d:=2) (r:=2) (s:=2) (t:=3) (v:=180) hm
      have h3 := gate_le (d:=6) (r:=3) (s:=3) (t:=4) (v:=90) hm
      have h4 := gate_le (d:=4) (r:=4) (s:=4) (t:=5) (v:=120) hm
      have h6 := gate_le (d:=12) (r:=6) (s:=6) (t:=7) (v:=234) hm
      have h6' := gate_le (d:=12) (r:=12) (s:=6) (t:=7) (v:=114) hm
      have h7 := gate_le (d:=7) (r:=7) (s:=7) (t:=8) (v:=93) hm
      norm_num only [Nat.reduceMod] at h2 h3 h4 h6 h6' h7
      dsimp only [f]
      simp only [w,c,Nat.cast_add,Nat.cast_ofNat,add_div]
      rw [hb']
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add le_rfl h2) h3) h4) h6) h6') h7
    _ ≤ ∑ m ∈ Icc 1 n, f m := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hm
        exact mem_Icc.mpr ⟨by omega,hhi⟩
      · intro m _ _
        dsimp only [f]
        exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (add_nonneg (charge_nonneg ..) (charge_nonneg ..)) (charge_nonneg ..))
          (charge_nonneg ..)) (charge_nonneg ..)) (charge_nonneg ..)) (charge_nonneg ..)
    _ = _ := by
      dsimp only [f]
      simp only [sum_add_distrib,charge_sum]
      norm_num

private theorem log_cert {p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : p * 10000000^1000 ≤ q * (10000000+r)^1000) :
    Real.log ((p:ℝ)/q) ≤ (r:ℝ)/10000 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) ≤ r := by positivity
  have h' : (p:ℝ)*10000000^1000 ≤ (q:ℝ)*(10000000+(r:ℝ))^1000 := by exact_mod_cast h
  have hx : (0:ℝ) < (10000000+(r:ℝ))/10000000 := by positivity
  have he : (p:ℝ)/q ≤ ((10000000+(r:ℝ))/10000000)^1000 := by
    rw [div_pow]
    apply (div_le_div_iff₀ hq' (by positivity)).2
    simpa only [mul_comm (q:ℝ)] using h'
  calc
    _ ≤ Real.log (((10000000+(r:ℝ))/10000000)^1000) :=
      Real.log_le_log (div_pos hp' hq') he
    _ = 1000 * Real.log ((10000000+(r:ℝ))/10000000) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hx]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_0 :
    Real.log ((2400:ℝ)/1198) ≤ (6951:ℝ)/10000 :=
  log_cert (by decide : 0 < 2400) (by decide : 0 < 1198)
    (r:=6951) (by decide +kernel)

private theorem band_bound_0 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 1 1 1 2, (1:ℝ)/m ≤ ((6951:ℝ)/10000)/1 := by
  have he := apBound (n:=n) (d:=1) (r:=1) (s:=1) (t:=2)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(1:ℝ)) log_bound_0 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_1 :
    Real.log ((3600:ℝ)/2394) ≤ (4081:ℝ)/10000 :=
  log_cert (by decide : 0 < 3600) (by decide : 0 < 2394)
    (r:=4081) (by decide +kernel)

private theorem band_bound_1 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 2 2 2 3, (1:ℝ)/m ≤ ((4081:ℝ)/10000)/2 := by
  have he := apBound (n:=n) (d:=2) (r:=2) (s:=2) (t:=3)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(2:ℝ)) log_bound_1 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_2 :
    Real.log ((4800:ℝ)/3576) ≤ (2945:ℝ)/10000 :=
  log_cert (by decide : 0 < 4800) (by decide : 0 < 3576)
    (r:=2945) (by decide +kernel)

private theorem band_bound_2 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 6 3 3 4, (1:ℝ)/m ≤ ((2945:ℝ)/10000)/6 := by
  have he := apBound (n:=n) (d:=6) (r:=3) (s:=3) (t:=4)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(6:ℝ)) log_bound_2 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_3 :
    Real.log ((6000:ℝ)/4780) ≤ (2274:ℝ)/10000 :=
  log_cert (by decide : 0 < 6000) (by decide : 0 < 4780)
    (r:=2274) (by decide +kernel)

private theorem band_bound_3 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 4 4 4 5, (1:ℝ)/m ≤ ((2274:ℝ)/10000)/4 := by
  have he := apBound (n:=n) (d:=4) (r:=4) (s:=4) (t:=5)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(4:ℝ)) log_bound_3 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_4 :
    Real.log ((8400:ℝ)/7116) ≤ (1659:ℝ)/10000 :=
  log_cert (by decide : 0 < 8400) (by decide : 0 < 7116)
    (r:=1659) (by decide +kernel)

private theorem band_bound_4 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 12 6 6 7, (1:ℝ)/m ≤ ((1659:ℝ)/10000)/12 := by
  have he := apBound (n:=n) (d:=12) (r:=6) (s:=6) (t:=7)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(12:ℝ)) log_bound_4 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_5 :
    Real.log ((8400:ℝ)/7116) ≤ (1659:ℝ)/10000 :=
  log_cert (by decide : 0 < 8400) (by decide : 0 < 7116)
    (r:=1659) (by decide +kernel)

private theorem band_bound_5 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 12 12 6 7, (1:ℝ)/m ≤ ((1659:ℝ)/10000)/12 := by
  have he := apBound (n:=n) (d:=12) (r:=12) (s:=6) (t:=7)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(12:ℝ)) log_bound_5 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem log_bound_6 :
    Real.log ((9600:ℝ)/8344) ≤ (1403:ℝ)/10000 :=
  log_cert (by decide : 0 < 9600) (by decide : 0 < 8344)
    (r:=1403) (by decide +kernel)

private theorem band_bound_6 {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ band n 7 7 7 8, (1:ℝ)/m ≤ ((1403:ℝ)/10000)/7 := by
  have he := apBound (n:=n) (d:=7) (r:=7) (s:=7) (t:=8)
    (by decide) (by decide) (by decide) (by omega) (by omega) hn (by decide) (by norm_num)
  norm_num at he
  have hv := div_le_div_of_nonneg_right (c:=(7:ℝ)) log_bound_6 (by norm_num)
  norm_num at hv ⊢
  exact he.trans hv

private theorem weight_large {n : ℕ} (hn : 1200 ≤ n) :
    ∑ m ∈ Ioc (n/2) n, w n m ≤ (999:ℚ)/1000 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (bound_by_bands n)
  push_cast at h
  have hR : (∑ m ∈ Ioc (n/2) n, ((w n m : ℚ):ℝ)) ≤ (999:ℝ)/1000 := by
    linarith [h, band_bound_0 hn, band_bound_1 hn, band_bound_2 hn, band_bound_3 hn,
      band_bound_4 hn, band_bound_5 hn, band_bound_6 hn]
  apply (Rat.cast_le (K:=ℝ)).1
  push_cast
  exact hR


private theorem c_decreases {lo n m : ℕ} (h : lo ≤ n) : c n m ≤ c lo m := by
  have cmp (d r s t v : ℕ) :
      (if gate n m d r s t then v else 0) ≤ (if gate lo m d r s t then v else 0) := by
    by_cases hn : gate n m d r s t
    · have h' : gate lo m d r s t :=
        ⟨hn.1, ((Nat.mul_le_mul_left s h).trans_lt hn.2.1), h.trans_lt hn.2.2⟩
      simp only [if_pos hn, if_pos h', le_refl]
    · simp [hn]
  unfold c
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (cmp ..)) (cmp ..)) (cmp ..)) (cmp ..)) (cmp ..)) (cmp ..)

private def roundW (n m : ℕ) : ℕ :=
  (1000000 * c n m + (180*m - 1))/(180*m)

private theorem roundW_ge {n m : ℕ} (hm : 0 < m) :
    w n m ≤ (roundW n m : ℚ)/1000000 := by
  have hp : 0 < 180*m := by omega
  have hx := Nat.mod_add_div (1000000*c n m+(180*m-1)) (180*m)
  have hy := Nat.mod_lt (1000000*c n m+(180*m-1)) hp
  have h : 1000000*c n m ≤ (180*m)*roundW n m := by unfold roundW; omega
  unfold w
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
  push_cast at *
  nlinarith only [show (1000000:ℚ)*c n m ≤ 180*m*roundW n m by exact_mod_cast h]

private def budget (lo hi : ℕ) : ℕ :=
  ∑ m ∈ Ioc (lo/2) hi, roundW lo m

private theorem w_window {n lo hi : ℕ} (hl : lo ≤ n) (hu : n ≤ hi)
    (hb : budget lo hi ≤ 1000000) : ∑ m ∈ Ioc (n/2) n, w n m ≤ 1 := by
  have hsub : Ioc (n/2) n ⊆ Ioc (lo/2) hi := by
    intro m hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨by omega,hm2.trans hu⟩
  have hR : (budget lo hi : ℚ)/1000000 ≤ 1 := by
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<1000000)).2
    simpa using (show (budget lo hi : ℚ) ≤ 1000000 by exact_mod_cast hb)
  calc
    _ ≤ ∑ m ∈ Ioc (n/2) n, (roundW lo m : ℚ)/1000000 := by
      apply sum_le_sum
      intro m hm
      have hp : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
      refine (roundW_ge hp).trans ?_
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (Nat.div_le_div_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left 1000000 (c_decreases (m:=m) hl)) _))
    _ ≤ ∑ m ∈ Ioc (lo/2) hi, (roundW lo m : ℚ)/1000000 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (budget lo hi : ℚ)/1000000 := by rw [← sum_div,budget,Nat.cast_sum]
    _ ≤ _ := hR

private def special (n : ℕ) : Bool := [59,83,89,103,104].contains n

private def validWindow (ab : ℕ × ℕ) : Bool :=
  (decide (ab.1 = ab.2) && special ab.1) || decide (budget ab.1 ab.2 ≤ 1000000)

private def contiguous (hi : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | lo, [] => decide (hi < lo)
  | lo, ab :: tail => decide (lo = ab.1) && contiguous hi (ab.2+1) tail

private theorem fitWindow {hi n : ℕ} (ll : List (ℕ × ℕ)) {lo : ℕ}
    (h : contiguous hi lo ll = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ ab ∈ ll, ab.1 ≤ n ∧ n ≤ ab.2 := by
  induction ll generalizing lo with
  | nil =>
    simp [contiguous] at h
    omega
  | cons ab tail ih =>
    simp only [contiguous, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hab : n ≤ ab.2
    · exact ⟨ab, List.mem_cons_self, h.1 ▸ hlo, hab⟩
    · obtain ⟨cd,hc,hl,hh⟩ := ih h.2 (by omega)
      exact ⟨cd,List.mem_cons_of_mem _ hc,hl,hh⟩
private def windows0 : List (ℕ × ℕ) := [
  (12,13), (14,14), (15,15), (16,17), (18,19),
  (20,20), (21,21), (22,23), (24,25), (26,26),
  (27,27), (28,29), (30,31), (32,32), (33,33)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked0 : windows0.all validWindow = true := by decide +kernel

private def windows1 : List (ℕ × ℕ) := [
  (34,35), (36,37), (38,39), (40,41), (42,43),
  (44,44), (45,45), (46,47), (48,48), (49,49),
  (50,51), (52,53), (54,54), (55,55), (56,56)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked1 : windows1.all validWindow = true := by decide +kernel

private def windows2 : List (ℕ × ℕ) := [
  (57,57), (58,58), (59,59), (60,61), (62,62),
  (63,63), (64,65), (66,67), (68,68), (69,69),
  (70,71), (72,73), (74,74), (75,75), (76,76)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked2 : windows2.all validWindow = true := by decide +kernel

private def windows3 : List (ℕ × ℕ) := [
  (77,77), (78,79), (80,80), (81,81), (82,82),
  (83,83), (84,84), (85,85), (86,86), (87,87),
  (88,88), (89,89), (90,90), (91,91), (92,92)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked3 : windows3.all validWindow = true := by decide +kernel

private def windows4 : List (ℕ × ℕ) := [
  (93,93), (94,94), (95,95), (96,97), (98,98),
  (99,99), (100,101), (102,102), (103,103), (104,104),
  (105,105), (106,107), (108,109), (110,110), (111,111)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked4 : windows4.all validWindow = true := by decide +kernel

private def windows5 : List (ℕ × ℕ) := [
  (112,113), (114,114), (115,115), (116,116), (117,117),
  (118,118), (119,119), (120,121), (122,122), (123,123),
  (124,125), (126,127), (128,128), (129,129), (130,131)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked5 : windows5.all validWindow = true := by decide +kernel

private def windows6 : List (ℕ × ℕ) := [
  (132,132), (133,133), (134,134), (135,135), (136,137),
  (138,139), (140,140), (141,141), (142,143), (144,145),
  (146,146), (147,147), (148,149), (150,151), (152,152)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked6 : windows6.all validWindow = true := by decide +kernel

private def windows7 : List (ℕ × ℕ) := [
  (153,153), (154,155), (156,157), (158,158), (159,159),
  (160,161), (162,163), (164,164), (165,165), (166,167),
  (168,169), (170,171), (172,173), (174,174), (175,175)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked7 : windows7.all validWindow = true := by decide +kernel

private def windows8 : List (ℕ × ℕ) := [
  (176,177), (178,179), (180,181), (182,183), (184,185),
  (186,187), (188,188), (189,189), (190,191), (192,193),
  (194,194), (195,195), (196,197), (198,199), (200,200)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked8 : windows8.all validWindow = true := by decide +kernel

private def windows9 : List (ℕ × ℕ) := [
  (201,201), (202,202), (203,203), (204,205), (206,207),
  (208,209), (210,211), (212,212), (213,213), (214,215),
  (216,217), (218,219), (220,221), (222,223), (224,224)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked9 : windows9.all validWindow = true := by decide +kernel

private def windows10 : List (ℕ × ℕ) := [
  (225,226), (227,227), (228,229), (230,230), (231,232),
  (233,233), (234,235), (236,237), (238,239), (240,241),
  (242,243), (244,245), (246,247), (248,249), (250,251)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked10 : windows10.all validWindow = true := by decide +kernel

private def windows11 : List (ℕ × ℕ) := [
  (252,253), (254,255), (256,257), (258,259), (260,261),
  (262,263), (264,265), (266,267), (268,269), (270,271),
  (272,272), (273,274), (275,275), (276,278), (279,279)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked11 : windows11.all validWindow = true := by decide +kernel

private def windows12 : List (ℕ × ℕ) := [
  (280,281), (282,283), (284,284), (285,286), (287,287),
  (288,290), (291,292), (293,293), (294,295), (296,297),
  (298,299), (300,301), (302,303), (304,305), (306,307)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked12 : windows12.all validWindow = true := by decide +kernel

private def windows13 : List (ℕ × ℕ) := [
  (308,309), (310,311), (312,313), (314,314), (315,316),
  (317,317), (318,319), (320,321), (322,323), (324,325),
  (326,327), (328,329), (330,331), (332,333), (334,335)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked13 : windows13.all validWindow = true := by decide +kernel

private def windows14 : List (ℕ × ℕ) := [
  (336,338), (339,339), (340,341), (342,343), (344,345),
  (346,347), (348,349), (350,351), (352,353), (354,355),
  (356,357), (358,359), (360,362), (363,363), (364,365)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked14 : windows14.all validWindow = true := by decide +kernel

private def windows15 : List (ℕ × ℕ) := [
  (366,367), (368,369), (370,371), (372,374), (375,377),
  (378,379), (380,381), (382,383), (384,385), (386,387),
  (388,389), (390,391), (392,393), (394,395), (396,398)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked15 : windows15.all validWindow = true := by decide +kernel

private def windows16 : List (ℕ × ℕ) := [
  (399,401), (402,404), (405,407), (408,410), (411,412),
  (413,414), (415,416), (417,419), (420,422), (423,424),
  (425,425), (426,427), (428,429), (430,431), (432,434)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked16 : windows16.all validWindow = true := by decide +kernel

private def windows17 : List (ℕ × ℕ) := [
  (435,437), (438,439), (440,441), (442,443), (444,446),
  (447,448), (449,449), (450,452), (453,454), (455,456),
  (457,459), (460,461), (462,464), (465,467), (468,470)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked17 : windows17.all validWindow = true := by decide +kernel

private def windows18 : List (ℕ × ℕ) := [
  (471,473), (474,475), (476,478), (479,479), (480,482),
  (483,485), (486,488), (489,491), (492,494), (495,497),
  (498,500), (501,503), (504,506), (507,509), (510,512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked18 : windows18.all validWindow = true := by decide +kernel

private def windows19 : List (ℕ × ℕ) := [
  (513,515), (516,518), (519,521), (522,524), (525,527),
  (528,531), (532,534), (535,536), (537,539), (540,543),
  (544,545), (546,548), (549,551), (552,554), (555,557)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked19 : windows19.all validWindow = true := by decide +kernel

private def windows20 : List (ℕ × ℕ) := [
  (558,560), (561,563), (564,566), (567,569), (570,573),
  (574,576), (577,579), (580,582), (583,585), (586,588),
  (589,591), (592,594), (595,597), (598,600), (601,603)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked20 : windows20.all validWindow = true := by decide +kernel

private def windows21 : List (ℕ × ℕ) := [
  (604,606), (607,608), (609,611), (612,615), (616,619),
  (620,622), (623,625), (626,629), (630,633), (634,636),
  (637,639), (640,643), (644,647), (648,651), (652,655)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked21 : windows21.all validWindow = true := by decide +kernel

private def windows22 : List (ℕ × ℕ) := [
  (656,659), (660,663), (664,666), (667,669), (670,673),
  (674,676), (677,679), (680,683), (684,687), (688,691),
  (692,694), (695,697), (698,700), (701,703), (704,706)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked22 : windows22.all validWindow = true := by decide +kernel

private def windows23 : List (ℕ × ℕ) := [
  (707,709), (710,713), (714,717), (718,720), (721,724),
  (725,727), (728,731), (732,735), (736,739), (740,743),
  (744,747), (748,751), (752,755), (756,759), (760,763)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked23 : windows23.all validWindow = true := by decide +kernel

private def windows24 : List (ℕ × ℕ) := [
  (764,767), (768,771), (772,775), (776,779), (780,783),
  (784,787), (788,791), (792,796), (797,799), (800,803),
  (804,807), (808,811), (812,815), (816,819), (820,823)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked24 : windows24.all validWindow = true := by decide +kernel

private def windows25 : List (ℕ × ℕ) := [
  (824,827), (828,831), (832,835), (836,839), (840,844),
  (845,847), (848,851), (852,855), (856,859), (860,863),
  (864,867), (868,871), (872,875), (876,880), (881,883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked25 : windows25.all validWindow = true := by decide +kernel

private def windows26 : List (ℕ × ℕ) := [
  (884,887), (888,891), (892,895), (896,899), (900,904),
  (905,908), (909,912), (913,916), (917,920), (921,924),
  (925,929), (930,933), (934,937), (938,941), (942,945)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked26 : windows26.all validWindow = true := by decide +kernel

private def windows27 : List (ℕ × ℕ) := [
  (946,950), (951,954), (955,958), (959,962), (963,966),
  (967,971), (972,976), (977,980), (981,985), (986,989),
  (990,995), (996,1000), (1001,1004), (1005,1009), (1010,1013)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked27 : windows27.all validWindow = true := by decide +kernel

private def windows28 : List (ℕ × ℕ) := [
  (1014,1017), (1018,1022), (1023,1027), (1028,1031), (1032,1037),
  (1038,1042), (1043,1047), (1048,1052), (1053,1057), (1058,1062),
  (1063,1067), (1068,1072), (1073,1076), (1077,1081), (1082,1085)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked28 : windows28.all validWindow = true := by decide +kernel

private def windows29 : List (ℕ × ℕ) := [
  (1086,1091), (1092,1097), (1098,1102), (1103,1106), (1107,1111),
  (1112,1115), (1116,1121), (1122,1127), (1128,1133), (1134,1139),
  (1140,1145), (1146,1151), (1152,1157), (1158,1163), (1164,1169)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked29 : windows29.all validWindow = true := by decide +kernel

private def windows30 : List (ℕ × ℕ) := [
  (1170,1175), (1176,1181), (1182,1187), (1188,1193), (1194,1199)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked30 : windows30.all validWindow = true := by decide +kernel

private def chunks : List {l : List (ℕ × ℕ) // l.all validWindow = true} := [
  ⟨windows0, checked0⟩,
  ⟨windows1, checked1⟩,
  ⟨windows2, checked2⟩,
  ⟨windows3, checked3⟩,
  ⟨windows4, checked4⟩,
  ⟨windows5, checked5⟩,
  ⟨windows6, checked6⟩,
  ⟨windows7, checked7⟩,
  ⟨windows8, checked8⟩,
  ⟨windows9, checked9⟩,
  ⟨windows10, checked10⟩,
  ⟨windows11, checked11⟩,
  ⟨windows12, checked12⟩,
  ⟨windows13, checked13⟩,
  ⟨windows14, checked14⟩,
  ⟨windows15, checked15⟩,
  ⟨windows16, checked16⟩,
  ⟨windows17, checked17⟩,
  ⟨windows18, checked18⟩,
  ⟨windows19, checked19⟩,
  ⟨windows20, checked20⟩,
  ⟨windows21, checked21⟩,
  ⟨windows22, checked22⟩,
  ⟨windows23, checked23⟩,
  ⟨windows24, checked24⟩,
  ⟨windows25, checked25⟩,
  ⟨windows26, checked26⟩,
  ⟨windows27, checked27⟩,
  ⟨windows28, checked28⟩,
  ⟨windows29, checked29⟩,
  ⟨windows30, checked30⟩]

private def windows : List (ℕ × ℕ) := chunks.flatMap Subtype.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem windows_complete : contiguous 1199 12 windows = true := by decide +kernel

private theorem window_valid_of_mem {ab : ℕ × ℕ} (hm : ab ∈ windows) :
    validWindow ab = true := by
  obtain ⟨entry, _, he⟩ := List.mem_flatMap.mp hm
  exact List.all_eq_true.mp entry.property ab he

private def specialData : ℕ → List ℕ
  | 59 => [34260, 32259, 31251, 30304, 39216, 28572, 41667, 27028, 35088, 38462, 50001, 24391, 47620, 23256, 45455, 32408, 43479, 21277, 41667, 20409, 40001, 19608, 38462, 18868, 37038, 18182, 35715, 17544, 34483, 16950]
  | 83 => [31747, 23256, 29438, 22223, 28986, 21277, 20834, 20409, 26667, 29412, 35898, 18868, 26389, 18182, 35715, 26316, 34483, 16950, 33334, 16394, 32259, 15874, 31251, 15385, 30304, 14926, 29412, 14493, 28572, 14085, 29167, 13699, 27028, 13334, 26316, 12988, 25642, 12659, 25001, 12346, 24391, 12049]
  | 89 => [22223, 28986, 21277, 20834, 20409, 26667, 19608, 35898, 18868, 27778, 24892, 17858, 26316, 22989, 16950, 33334, 16394, 32259, 22620, 31251, 15385, 30304, 14926, 29412, 14493, 28572, 14085, 27778, 13699, 27028, 13334, 26316, 12988, 25642, 12659, 25001, 12346, 24391, 12049, 25001, 11765, 23256, 11495, 22728, 11236]
  | 103 => [24909, 18868, 24692, 22367, 17858, 17544, 22989, 16950, 24445, 16394, 21506, 23810, 16667, 15385, 20203, 14926, 27451, 21740, 28572, 14085, 27778, 13699, 27028, 20001, 26316, 12988, 25642, 12659, 25001, 12346, 24391, 12049, 23810, 11765, 23256, 11495, 25253, 11236, 22223, 10990, 21740, 10753, 21277, 10527, 20834, 10310, 20409, 10102, 20001, 9901, 19608, 9709]
  | 104 => [18868, 24692, 22367, 17858, 17544, 22989, 16950, 24445, 16394, 21506, 23810, 16667, 21063, 20203, 14926, 27451, 21740, 28572, 14085, 27778, 13699, 27028, 20001, 26316, 12988, 25642, 12659, 25001, 12346, 24391, 12049, 23810, 11765, 23256, 11495, 25253, 11236, 22223, 10990, 21740, 10753, 21277, 10527, 20834, 10310, 20409, 10102, 20001, 9901, 19608, 9709, 19231]
  | _ => []

private def weightSpecial (n m : ℕ) : ℕ :=
  (specialData n)[m-(n/2+1)]?.getD 0

private def specialProof (n : ℕ) : Prop :=
  (∑ m ∈ Ioc (n/2) n, weightSpecial n m) ≤ 1000000 ∧
  ∀ a ∈ Icc 1 n, n < a*a → n < 10*a →
    1000000 ≤ a * (∑ m ∈ (Ioc (n/2) n).filter (a ∣ ·), weightSpecial n m)

private theorem special_ok {n : ℕ} (h : special n = true) : specialProof n := by
  have h' : n=59 ∨ n=83 ∨ n=89 ∨ n=103 ∨ n=104 := by simpa [special] using h
  rcases h' with rfl | rfl | rfl | rfl | rfl <;> unfold specialProof <;> decide +kernel

private theorem special_sum {n : ℕ} {A : Finset ℕ} (h : special n = true)
    (hA : IsLcmFree n A) (hs : ∀ a ∈ A, n < a*a) (h9 : ∀ a ∈ A, n < 10*a) :
    ∑ a ∈ A, (1:ℚ)/a ≤ 1 := by
  obtain ⟨hh,hc⟩ := special_ok h
  let v (m : ℕ) : ℚ := (weightSpecial n m : ℚ)/1000000
  have hc' : ∀ a ∈ A, (1:ℚ)/a ≤ ∑ m ∈ (Ioc (n/2) n).filter (a ∣ ·), v m := by
    intro a ha
    have hh := hc a (hA.1 ha) (hs a ha) (h9 a ha)
    have hpos : (0:ℚ) < a := by exact_mod_cast (mem_Icc.mp (hA.1 ha)).1
    unfold v
    rw [← sum_div,← Nat.cast_sum]
    apply (div_le_div_iff₀ hpos (by norm_num)).2
    push_cast
    exact_mod_cast (show 1000000 ≤ (∑ m ∈ (Ioc (n/2) n).filter (a ∣ ·), weightSpecial n m)*a by
      rw [Nat.mul_comm]; exact hh)
  have hb := sum_bound_of_cover hA (W:=v) (by intro m hm; dsimp [v]; positivity) hc'
  apply hb.trans
  unfold v
  rw [← sum_div,← Nat.cast_sum]
  exact (div_le_iff₀ (by norm_num : (0:ℚ)<1000000)).2 (by
    simp only [one_mul]; exact_mod_cast hh)

private theorem nine_band_sum {n : ℕ} {A : Finset ℕ} (hn : 12 ≤ n)
    (hA : IsLcmFree n A) (hs : ∀ a ∈ A, n < a*a) (h9 : ∀ a ∈ A, n < 10*a) :
    ∑ a ∈ A, (1:ℚ)/a ≤ 1 := by
  have hcov := sum_bound_of_cover hA (W:=w n) (fun m _ => w_nonneg n m) (fun a ha =>
    covers ((mem_Icc.mp (hA.1 ha)).1) ((mem_Icc.mp (hA.1 ha)).2) (hs a ha) (h9 a ha))
  by_cases hh : 1200 ≤ n
  · exact hcov.trans ((weight_large hh).trans (by norm_num))
  obtain ⟨p,hp,hl,hu⟩ := fitWindow windows windows_complete hn (by omega)
  have he := window_valid_of_mem hp
  simp only [validWindow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨hab,hsp⟩ | b
  · obtain rfl : n=p.1 := by omega
    exact special_sum hsp hA hs h9
  · exact hcov.trans (w_window hl hu b)

private theorem loss_bound {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A)
    (hs : ∑ a ∈ A, (1:ℚ)/a ≤ 1) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((uncovered n A).card : ℚ) := by
  have hcount := OMA.R_Erdos542_erdos_542_variants_only_two_R1.count_identity hA
  have hterm : ∀ a ∈ A, ((n % a : ℕ):ℚ)/a = n*((1:ℚ)/a) - ((n/a : ℕ):ℚ) := by
    intro a ha
    have hn0 : (a:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ((mem_Icc.mp (hA.1 ha)).1))
    have hdm : (n:ℚ) = (a:ℚ)*((n/a:ℕ):ℚ)+((n%a:ℕ):ℚ) := by
      exact_mod_cast (Nat.div_add_mod n a).symm
    field_simp
    linarith
  rw [sum_congr rfl hterm,sum_sub_distrib,← mul_sum]
  have hc : (∑ a ∈ A, ((n/a:ℕ):ℚ)) + ((uncovered n A).card:ℚ) = n := by exact_mod_cast hcount
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℚ) ≤ n)
  linarith

/-- All families above both the square-root and (n/10) cutoffs satisfy the conjectured bound. -/
theorem nine_band {n : ℕ} {A : Finset ℕ} (hn : 12 ≤ n)
    (hA : IsLcmFree n A) (hs : ∀ a ∈ A, n < a*a) (h9 : ∀ a ∈ A, n < 10*a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((uncovered n A).card : ℚ) :=
  loss_bound hA (nine_band_sum hn hA hs h9)

/-- Above the threshold 90 the relative cutoff alone implies the upper bound. -/
theorem sum_inv_le_one_of_cutoff {n : ℕ} {A : Finset ℕ}
    (hn : 90 ≤ n) (hA : IsLcmFree n A) (h9 : ∀ a ∈ A, n < 10*a) :
    ∑ a ∈ A, (1:ℚ)/a ≤ 1 := by
  apply nine_band_sum (by omega) hA _ h9
  intro a ha
  have hh := h9 a ha
  have ha10 : 10 ≤ a := by omega
  exact hh.trans_le (Nat.mul_le_mul_right a ha10)

/-- The arithmetic-progression bound has a uniform gap for large thresholds. -/
theorem sum_inv_le_999_of_cutoff {n : ℕ} {A : Finset ℕ}
    (hn : 1200 ≤ n) (hA : IsLcmFree n A) (h9 : ∀ a ∈ A, n < 10*a) :
    ∑ a ∈ A, (1:ℚ)/a ≤ (999:ℚ)/1000 := by
  refine (sum_bound_of_cover hA (W:=w n) (fun m _ => w_nonneg n m) ?_).trans (weight_large hn)
  intro a ha
  have hh := h9 a ha
  have ha10 : 10 ≤ a := by omega
  have hs := hh.trans_le (Nat.mul_le_mul_right a ha10)
  exact covers ((mem_Icc.mp (hA.1 ha)).1) ((mem_Icc.mp (hA.1 ha)).2) hs hh

/-- The next band, with maximum quotient 10. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → IsLcmFree n A → (∀ a ∈ A, n < a*a) →
    (∀ a ∈ A, n < 11*a) → (∃ a ∈ A, 10*a ≤ n) →
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((uncovered n A).card : ℚ)

/-- The remaining unbounded-quotient case, starting at quotient 11. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → IsLcmFree n A → (∀ a ∈ A, n < a*a) →
    (∃ a ∈ A, 11*a ≤ n) →
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((uncovered n A).card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.H2 := by
  intro h1 h2 n A hn hA hs _
  by_cases h : ∀ a ∈ A, n < 10*a
  · exact nine_band hn hA hs h
  · have he : ∃ a ∈ A, 10*a ≤ n := by push Not at h; exact h
    by_cases h' : ∀ a ∈ A, n < 11*a
    · exact h1 n A hn hA hs h' he
    · push Not at h'
      exact h2 n A hn hA hs h'

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2

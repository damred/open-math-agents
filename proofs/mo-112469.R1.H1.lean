import OMAReductions.R_mo_112469_R1

-- Step mo-112469.R1.H1: hypothesis H1 of reduction mo-112469.R1
-- Credit: @damred
-- H1 := ∀ (m : ℕ), 0 < m → ∀ σ : Equiv.Perm (Fin m), ∃ h ∈ classTranspositionGroup, ∀ (i : Fin m) (k : ℤ), h ((i.val : ℤ)+k*m) = ((σ i).val : ℤ)+k*m

/-!
Induction over products of swaps (`Equiv.Perm.swap_induction_on`). The swap of `x, y : Fin m`
lifts to `trf m x y`, which exchanges the residue classes `x (mod m)` and `y (mod m)` by
translation and fixes everything else: a class transposition.
-/

namespace OMA.H_mo_112469_R1_H1

open OMA.S_mo_112469

/-- Exchange the residue classes `a (mod m)` and `b (mod m)` by translation. -/
def trf (m a b : ℤ) (x : ℤ) : ℤ :=
  if x % m = a then x + (b - a) else if x % m = b then x + (a - b) else x

theorem emod_shift {m a b x : ℤ} (hb0 : 0 ≤ b) (hbm : b < m) (hx : x % m = a) :
    (x + (b - a)) % m = b := by
  have h := Int.mul_ediv_add_emod x m
  rw [hx] at h
  rw [show x + (b - a) = b + m * (x / m) by linarith, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hb0 hbm]

theorem class_emod {m a : ℤ} (ha0 : 0 ≤ a) (ham : a < m) (k : ℤ) : (a + k * m) % m = a := by
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha0 ham]

theorem trf_invol {m a b : ℤ} (ha0 : 0 ≤ a) (ham : a < m) (hb0 : 0 ≤ b) (hbm : b < m)
    (hab : a ≠ b) : Function.Involutive (trf m a b) := by
  intro x
  by_cases h1 : x % m = a
  · have e := emod_shift hb0 hbm h1
    have t1 : trf m a b x = x + (b - a) := by unfold trf; rw [if_pos h1]
    rw [t1]
    unfold trf
    rw [if_neg (by rw [e]; exact Ne.symm hab), if_pos e]
    ring
  · by_cases h2 : x % m = b
    · have e := emod_shift ha0 ham h2
      have t1 : trf m a b x = x + (a - b) := by unfold trf; rw [if_neg h1, if_pos h2]
      rw [t1]
      unfold trf
      rw [if_pos e]
      ring
    · have t1 : trf m a b x = x := by unfold trf; rw [if_neg h1, if_neg h2]
      rw [t1, t1]

theorem isCT {m a b : ℤ} (ha0 : 0 ≤ a) (ham : a < m) (hb0 : 0 ≤ b) (hbm : b < m)
    (hab : a ≠ b) : IsClassTransposition ((trf_invol ha0 ham hb0 hbm hab).toPerm _) := by
  refine ⟨a, b, m, m, ha0, ham, hb0, hbm, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ ⟨l, hl⟩
    dsimp only at hl
    have e1 := class_emod ha0 ham k
    have e2 := class_emod hb0 hbm l
    rw [← hl] at e1
    exact hab (e1.symm.trans e2)
  · intro k
    have e1 := class_emod ha0 ham k
    have e2 := class_emod hb0 hbm k
    constructor
    · show trf m a b (a + k * m) = b + k * m
      unfold trf
      rw [if_pos e1]
      ring
    · show trf m a b (b + k * m) = a + k * m
      unfold trf
      rw [if_neg (by rw [e2]; exact Ne.symm hab), if_pos e2]
      ring
  · intro x hx1 hx2
    show trf m a b x = x
    have h := Int.mul_ediv_add_emod x m
    have h1 : x % m ≠ a := fun e => hx1 ⟨x / m, by rw [e] at h; linarith⟩
    have h2 : x % m ≠ b := fun e => hx2 ⟨x / m, by rw [e] at h; linarith⟩
    unfold trf
    rw [if_neg h1, if_neg h2]

theorem trf_lift {m : ℕ} (_hm : 0 < m) (x y j : Fin m) (k : ℤ) :
    trf m x.val y.val ((j.val : ℤ) + k * m) = ((Equiv.swap x y j).val : ℤ) + k * m := by
  have hj : ((j.val : ℤ) + k * m) % m = j.val :=
    class_emod (by positivity) (by exact_mod_cast j.isLt) k
  unfold trf
  rw [hj]
  by_cases h1 : j = x
  · subst h1
    rw [if_pos rfl, Equiv.swap_apply_left]
    ring
  · have h1' : (j.val : ℤ) ≠ x.val := fun e => h1 (Fin.ext (by exact_mod_cast e))
    rw [if_neg h1']
    by_cases h2 : j = y
    · subst h2
      rw [if_pos rfl, Equiv.swap_apply_right]
      ring
    · have h2' : (j.val : ℤ) ≠ y.val := fun e => h2 (Fin.ext (by exact_mod_cast e))
      rw [if_neg h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

end OMA.H_mo_112469_R1_H1

open OMA.S_mo_112469 OMA.H_mo_112469_R1_H1 in
theorem OMA.solution : OMA.R_mo_112469_R1.H1 := by
  intro m hm σ
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · exact ⟨1, Subgroup.one_mem _, fun i k => rfl⟩
  · intro f x y hxy ih
    obtain ⟨h, hmem, hh⟩ := ih
    have hxy' : (x.val : ℤ) ≠ y.val := fun e => hxy (Fin.ext (by exact_mod_cast e))
    have ha0 : (0 : ℤ) ≤ x.val := by positivity
    have hb0 : (0 : ℤ) ≤ y.val := by positivity
    have ham : (x.val : ℤ) < m := by exact_mod_cast x.isLt
    have hbm : (y.val : ℤ) < m := by exact_mod_cast y.isLt
    refine ⟨(trf_invol ha0 ham hb0 hbm hxy').toPerm _ * h,
      Subgroup.mul_mem _ (Subgroup.subset_closure (isCT ha0 ham hb0 hbm hxy')) hmem,
      fun i k => ?_⟩
    rw [Equiv.Perm.mul_apply, hh, Equiv.Perm.mul_apply]
    exact trf_lift hm x y (f i) k

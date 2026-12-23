import OMAStatements.S_mo_93626
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @damred
open OMA.S_mo_93626

theorem OMA.solution : type_of% @OMA.S_mo_93626.main := by
  intro F _ D leibniz
  have one : D 1 = 0 := by
    have e := leibniz 1 1
    rw [one_mul, one_mul, mul_one] at e
    linear_combination -e
  -- Inverting the displacement linearizes the Riccati equation.
  have inv (u : F) (hu : u ≠ 0) : D u⁻¹ = -(D u) * (u⁻¹)^2 := by
    have e := leibniz u u⁻¹
    rw [mul_inv_cancel₀ hu, one] at e
    calc
      D u⁻¹ = (D u * u⁻¹ + u * D u⁻¹) * u⁻¹ - D u * (u⁻¹)^2 := by field_simp; ring
      _ = _ := by rw [← e]; ring
  constructor
  · intro a b c d
    simp only [miura, Prod.mk.injEq, neg_inj]
    constructor
    · rintro ⟨h, e⟩
      have hd : d = b - (c-a) := by linear_combination -h
      rw [hd, map_sub] at e
      by_cases hc : c-a = 0
      · exact Or.inl ⟨sub_eq_zero.mp hc, by rw [hd, hc, sub_zero]⟩
      right
      refine ⟨(c-a)⁻¹, inv_ne_zero hc, ?_, by rw [inv_inv]; ring, by rw [inv_inv, hd]⟩
      have key : D (c-a) = (c-a)^2 - (b-a)*(c-a) := by linear_combination -e
      rw [inv _ hc, key]
      field_simp
      ring
    · rintro (⟨rfl,rfl⟩ | ⟨u,hu,du,rfl,rfl⟩)
      · exact ⟨rfl,rfl⟩
      refine ⟨by ring, ?_⟩
      rw [map_sub, inv u hu, du]
      field_simp
      ring
  · intro t ht dt a b c d _ db _ dd
    -- At a simple pole, the two coefficients fix the sum and (a+1)b.
    simp only [miura, Prod.mk.injEq, neg_inj, leibniz, db, dd, dt]
    constructor
    · rintro ⟨s,e⟩
      have h : a + b = c + d := mul_right_cancel₀ ht (by simpa only [add_mul] using s)
      have hd : d = a+b-c := by linear_combination -h
      rw [hd] at e
      have fac : (c-a)*(c-(b-1)) = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 ht)
        linear_combination e
      rcases mul_eq_zero.mp fac with h1 | h2
      · left
        exact ⟨sub_eq_zero.mp h1, by linear_combination hd - h1⟩
      · right
        exact ⟨sub_eq_zero.mp h2, by linear_combination hd - h2⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> constructor <;> ring

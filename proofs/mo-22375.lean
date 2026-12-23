import OMAStatements.S_mo_22375

-- Credit: @damred
open OMA.S_mo_22375

namespace AffineLinkage

variable {L x d y e : ℤ}

-- Keep the sign separate from the translation index. A finite reflection
-- changes only the sign, while an affine one also moves the index by one.
lemma normalForm (h : Orbit L x d y e) :
    ∃ n : ℤ, (y = x + 2*n*L ∨ y = -(x + 2*n*L)) ∧ e = d - n*x - n^2*L := by
  induction h with
  | start => exact ⟨0, Or.inl (by ring), by ring⟩
  | finite _ ih =>
    obtain ⟨n,hs,he⟩ := ih
    refine ⟨n, ?_, he⟩
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  | affine _ ih =>
    obtain ⟨n,hs,rfl⟩ := ih
    rcases hs with rfl | rfl
    · exact ⟨n-1, Or.inr (by ring), by ring⟩
    · exact ⟨n+1, Or.inl (by ring), by ring⟩

-- Either direction of translation is a product of the two reflections.
lemma translate (L x d n : ℤ) :
    Orbit L x d (x + 2*n*L) (d - n*x - n^2*L) := by
  induction n using Int.induction_on with
  | zero => simpa using (Orbit.start : Orbit L x d x d)
  | succ i ih =>
    convert ih.finite.affine using 1 <;> ring
  | pred i ih =>
    convert ih.affine.finite using 1 <;> ring

end AffineLinkage

open AffineLinkage in
theorem OMA.solution : type_of% @OMA.S_mo_22375.main := by
  intro L x d
  constructor
  · intro y e
    refine ⟨normalForm, ?_⟩
    rintro ⟨n,hs,rfl⟩
    rcases hs with rfl | rfl
    · exact translate L x d n
    · exact (translate L x d n).finite
  by_cases fixed : L = 0 ∧ x = 0
  · obtain ⟨rfl,rfl⟩ := fixed
    left
    refine ⟨rfl,rfl,?_⟩
    intro y e h
    obtain ⟨n,hn⟩ := normalForm h
    simpa using hn
  -- At shifted level zero the degree
  -- distinguishes the translates.
  right
  refine ⟨fun n => (x + 2*n*L, d - n*x - n^2*L), ?_, translate L x d⟩
  intro i j h
  by_cases hL : L = 0
  · have hx : x ≠ 0 := fun h' => fixed ⟨hL,h'⟩
    have e := congrArg Prod.snd h
    simp only [hL, mul_zero, sub_zero] at e
    exact mul_right_cancel₀ hx (by linear_combination -e)
  · have e := congrArg Prod.fst h
    change x + 2*i*L = x + 2*j*L at e
    have he : 2*i = 2*j := mul_right_cancel₀ hL (add_left_cancel e)
    omega

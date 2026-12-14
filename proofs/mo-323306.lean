import OMAStatements.S_mo_323306
import Mathlib

-- Credit: @damred
-- Evaluating at y and z cancels the normalizing constant in the lower bound.
open OMA.S_mo_323306

theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X inst w
  have triangle (a b c : X) : dist a b ≤ dist a c + dist b c := by
    rw [dist_comm b c]
    exact dist_triangle a c b
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨by simp [horofunction], lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro a b
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    unfold horofunction
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [dist_triangle b a y, dist_comm b a]
    · linarith [dist_triangle a b y]
  · intro y z
    let S := Set.range fun x : X => |horofunction w y x - horofunction w z x|
    have upper : ∀ t ∈ S, t ≤ 2 * dist y z := by
      rintro _ ⟨x, rfl⟩
      unfold horofunction
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [dist_triangle x y z, triangle w y z]
      · linarith [triangle x y z, dist_triangle w y z]
    have bd : BddAbove S := ⟨2 * dist y z, fun _ ht => upper _ ht⟩
    have atPoint (x : X) : |horofunction w y x - horofunction w z x| ≤ sSup S :=
      le_csSup bd ⟨x, rfl⟩
    have ne : S.Nonempty := ⟨_, w, rfl⟩
    refine ⟨?_, csSup_le ne upper⟩
    have hy := (abs_le.mp (atPoint y)).1
    have hz := (abs_le.mp (atPoint z)).2
    unfold horofunction at hy hz
    rw [dist_self] at hy
    rw [dist_self, dist_comm z y] at hz
    linarith
  · intro y z h
    have hy := congrFun h y
    have hz := congrFun h z
    unfold horofunction at hy hz
    rw [dist_self] at hy
    rw [dist_self, dist_comm z y] at hz
    apply dist_eq_zero.mp
    linarith

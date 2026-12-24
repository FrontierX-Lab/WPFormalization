import Mathlib.Data.List.Basic

/-! The positions and contents of the marked visits determine the
original list in which the unmarked visits also occur. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

theorem optionalMarkLists_eq {A : Type*} (l r : List (Option A))
    (hPositions : l.map Option.isSome = r.map Option.isSome)
    (hMarks : l.filterMap id = r.filterMap id) : l = r := by
  induction l generalizing r with
  | nil => simpa using hPositions
  | cons a l ih =>
    cases r with
    | nil => simp at hPositions
    | cons b r =>
      have ⟨hPresence,hTail⟩ := List.cons.inj hPositions
      cases a with
      | none =>
        cases b with
        | none => exact congrArg (List.cons none) (ih r hTail hMarks)
        | some b => cases hPresence
      | some a =>
        cases b with
        | none => cases hPresence
        | some b =>
          have ⟨hHead,hRest⟩ := List.cons.inj hMarks
          rw [hHead,ih r hTail hRest]

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

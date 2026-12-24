import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestNonrightAngles
import Mathlib.Data.Fintype.EquivFin

/-! The original depth-first cubic order is exactly the actual angle-coordinate order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open WP.V5.Brownian.BC.Geometry Common VertexRoot
open Common.Followup CyclicReroot

private def actualCubicCoordinateIndex : (s : Shape) → CubicIndex s → Fin s.numNodes
  | .nil, c => Empty.elim c
  | .node () l r, .inl _ => ⟨0, by simp only [BinaryTree.numNodes]; omega⟩
  | .node () l r, .inr (.inl c) => ⟨(actualCubicCoordinateIndex l c).val + 1, by
      have := (actualCubicCoordinateIndex l c).isLt
      simp only [BinaryTree.numNodes]
      omega⟩
  | .node () l r, .inr (.inr c) => ⟨l.numNodes + (actualCubicCoordinateIndex r c).val + 1, by
      have := (actualCubicCoordinateIndex r c).isLt
      simp only [BinaryTree.numNodes]
      omega⟩

private theorem actualCubicCoordinateIndex_injective (s : Shape) :
    Function.Injective (actualCubicCoordinateIndex s) := by
  induction s with
  | nil => exact fun c => Empty.elim c
  | node u l r il ir =>
    cases u
    intro a b h
    have hv := congrArg Fin.val h
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    · cases a
      cases b
      rfl
    · simp only [actualCubicCoordinateIndex] at hv
      omega
    · simp only [actualCubicCoordinateIndex] at hv
      omega
    · simp only [actualCubicCoordinateIndex] at hv
      omega
    · have hh : actualCubicCoordinateIndex l a = actualCubicCoordinateIndex l b := by
        apply Fin.ext
        simp only [actualCubicCoordinateIndex] at hv
        omega
      rw [il hh]
    · have ha := (actualCubicCoordinateIndex l a).isLt
      simp only [actualCubicCoordinateIndex] at hv
      omega
    · simp only [actualCubicCoordinateIndex] at hv
      omega
    · have hb := (actualCubicCoordinateIndex l b).isLt
      simp only [actualCubicCoordinateIndex] at hv
      omega
    · have hh : actualCubicCoordinateIndex r a = actualCubicCoordinateIndex r b := by
        apply Fin.ext
        simp only [actualCubicCoordinateIndex] at hv
        omega
      rw [ir hh]

/-- Each intrinsic cubic vertex names one position in the original coordinate vector. -/
noncomputable def actualFiniteCubicCoordinateEquiv (s : Shape) : CubicIndex s ≃ Fin s.numNodes := by
  let _ : Fintype (CubicIndex s) := Fintype.ofFinite _
  apply Equiv.ofBijective (actualCubicCoordinateIndex s)
  apply (Fintype.bijective_iff_injective_and_card (actualCubicCoordinateIndex s)).2
  refine ⟨actualCubicCoordinateIndex_injective s,?_⟩
  rw [←Nat.card_eq_fintype_card,cubicIndex_card,Fintype.card_fin]

/-- The original angle readout agrees with the order of intrinsic cubics. -/
theorem actual_finite_cubic_angles_coordinate (s : Shape) (x : Coordinates s) (c : CubicIndex s) :
    cubicAngles s x c = x (actualFiniteCubicCoordinateEquiv s c) := by
  change cubicAngles s x c = x (actualCubicCoordinateIndex s c)
  induction s with
  | nil => exact Empty.elim c
  | node u l r hl hr =>
    cases u
    rcases c with _ | (c | c)
    · rfl
    · change cubicAngles l (leftCoordinates l r x) c = _
      rw [hl]
      rfl
    · change cubicAngles r (rightCoordinates l r x) c = _
      rw [hr]
      rfl

end WP.V5.Brownian.BC.FiniteForestCoding

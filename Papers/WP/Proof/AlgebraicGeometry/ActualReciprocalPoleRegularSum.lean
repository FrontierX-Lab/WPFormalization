import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech

/-! Adding an actual regular section near a pole preserves its
reciprocal chart after shrinking by the true denominator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

set_option maxHeartbeats 750000 in
-- The unit and its inverse live on the same basic open of the original structure sheaf.
/-- A regular correction to a pole has reciprocal coordinate
`g / (1 + g * b)` on the actual denominator open. Its nonvanishing
locus on that open is unchanged. -/
theorem exists_actualReciprocalRegularSumChart
    (A V : X.Opens) (g b : Γ(X, A)) (f : Γ(X, V))
    (h : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f =
        1 + actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) (g * b)) :
    let B := X.basicOpen (1 + g * b)
    ∃ g' : Γ(X, B),
      B ⊔ X.basicOpen g = A ∧ X.basicOpen g' = B ⊓ X.basicOpen g ∧
        actualPoleRestrict (show B ⊓ V ≤ B from inf_le_left) g' *
          actualPoleRestrict (show B ⊓ V ≤ V from inf_le_right) f = 1 := by
  let t := 1 + g * b
  let B := X.basicOpen t
  let hBA : B ≤ A := X.basicOpen_le _
  have hUnit : IsUnit (actualPoleRestrict hBA t) :=
    X.toRingedSpace.isUnit_res_basicOpen t
  let a := hUnit.unit
  let g' : Γ(X, B) := actualPoleRestrict hBA g * (↑a⁻¹ : Γ(X, B))
  refine ⟨g', ?_, ?_, ?_⟩
  · apply le_antisymm (sup_le hBA (X.basicOpen_le g))
    have e : A ≤ B ⊔ X.basicOpen (-(g * b)) := by
      have hsum := X.basicOpen_add_le t (-(g * b))
      rw [show t + -(g * b) = 1 by simp [t], X.basicOpen_one] at hsum
      exact hsum
    apply e.trans (sup_le_sup_left ?_ B)
    rw [← neg_one_mul, X.basicOpen_mul, X.basicOpen_mul]
    exact inf_le_right.trans inf_le_left
  · change X.basicOpen (actualPoleRestrict hBA g * (↑a⁻¹ : Γ(X, B))) = _
    rw [X.basicOpen_mul, X.basicOpen_of_isUnit (a⁻¹).isUnit,
      inf_eq_left.mpr (X.basicOpen_le _), X.basicOpen_res]
  · let W := B ⊓ V
    let hWA : W ≤ A ⊓ V := inf_le_inf_right V hBA
    let r : Γ(X, B) ⟶ Γ(X, W) := actualPoleRestrict inf_le_left
    have hLocal := congrArg (actualPoleRestrict hWA) h
    rw [map_mul, map_add, map_one, actualPoleRestrict_comp,
      actualPoleRestrict_comp, actualPoleRestrict_comp] at hLocal
    change r (actualPoleRestrict hBA g * (↑a⁻¹ : Γ(X, B))) *
      actualPoleRestrict inf_le_right f = 1
    rw [map_mul, actualPoleRestrict_comp, mul_right_comm, hLocal]
    have ht : r (a : Γ(X, B)) =
        1 + actualPoleRestrict (show W ≤ A from hWA.trans inf_le_left) (g * b) := by
      rw [hUnit.unit_spec, actualPoleRestrict_comp, map_add, map_one]
    change (1 + actualPoleRestrict (show W ≤ A from hWA.trans inf_le_left) (g * b)) *
      r (↑a⁻¹ : Γ(X, B)) = 1
    rw [← ht, ← map_mul, show (a : Γ(X, B)) * (↑a⁻¹ : Γ(X, B)) = 1 from a.mul_inv, map_one]

end WP.AlgebraicGeometry.MarkedCurves

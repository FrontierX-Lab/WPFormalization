import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualMarkedPantsRigidity
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualFixedFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsOrbifoldMass

/-! A realized original pants representation supplies the actual fixed
physical coordinate chart and the finite quotient measure on the full fibre. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3}
    (D : ReferencePants R P 0) {L : Fin 3 → ℝ}

include D in
/-- The full original marked pants quotient has a single class on each
physical boundary tuple. The proof uses literal conjugacy on the deck. -/
theorem actual_marked_pants_subsingleton : Subsingleton (MarkedClass P L) := by
  constructor
  intro x y
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  obtain ⟨σ,rfl⟩ := Quot.exists_rep y
  exact Quot.sound (TraceCoordinates.actual_original_pants_representations_conjugate
    R P D L ρ σ)

include D in
/-- Forgetting the marking gives the same unique actual pants class. -/
theorem actual_moduli_pants_subsingleton : Subsingleton (Moduli P L) := by
  let := actual_marked_pants_subsingleton (L := L) D
  constructor
  intro x y
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  obtain ⟨σ,rfl⟩ := Quot.exists_rep y
  exact congrArg (forgetMarking P L) (Subsingleton.elim (toMarkedClass ρ) (toMarkedClass σ))

private theorem pants_cuffs_isEmpty : IsEmpty (Fin (pantsDimension 0 3)) := by
  rw [show pantsDimension 0 3 = 0 by decide]
  infer_instance

/-- The fixed empty internal coordinate vectors give the genuine FN chart
of the whole marked fibre as soon as one original representative is realized. -/
def actualFixedMarkedPantsCoordinates (ρ : MarkedRepresentation P L) :
    ClassicalFNCoordinates D L := by
  let : IsEmpty (Fin (pantsDimension 0 3)) := pants_cuffs_isEmpty
  let : Subsingleton (MarkedClass P L) := actual_marked_pants_subsingleton D
  let : Subsingleton (FNCoordinateSpace 0 3) := by unfold FNCoordinateSpace; infer_instance
  let z : PositiveFNDomain 0 3 := ⟨(fun _ => 1, fun _ => 0), fun _ => zero_lt_one⟩
  exact {
    physicalTwists := fun _ i _ => isEmptyElim i
    chart := {
      toFun := fun _ => z
      invFun := fun _ => toMarkedClass ρ
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
    actualLength := fun _ i => isEmptyElim i
    actualTwist := fun _ _ i _ _ => isEmptyElim i }

/-- The original marked FN measure is invariant under the actual label
preserving action since the full marked pants quotient is a singleton. -/
theorem actual_fixed_pants_markedMeasurePreserving (M : GeometricMarkingGroup P)
    (F : ClassicalFNCoordinates D L) (a : MappingClass P M) :
    MeasurePreserving (move P L (actualBorderedInversePrecompositionAction P L M) a)
      (markedFNMeasure F) (markedFNMeasure F) := by
  let : Subsingleton (MarkedClass P L) := actual_marked_pants_subsingleton D
  rw [show move P L (actualBorderedInversePrecompositionAction P L M) a = id by
    funext x
    exact Subsingleton.elim _ _]
  exact MeasurePreserving.id _

/-- The full finite isotropy orbifold measure of an actual pants fibre
is realized on the literal geometric quotient. -/
theorem exists_actual_fixed_marked_pants_orbifold (M : GeometricMarkingGroup P)
    (F : ClassicalFNCoordinates D L) (hL : ∀ i, 0 ≤ L i) :
    ∃ μ : Measure (Moduli P L), μ univ ≠ ⊤ ∧
      Nonempty (OrbifoldMeasureCharts P F M
        (actualBorderedInversePrecompositionAction P L M) μ) := by
  obtain ⟨μ, ⟨O⟩⟩ := exists_actual_fixed_bordered_orbifoldMeasure F M hL
    (actual_fixed_pants_markedMeasurePreserving D M F)
  refine ⟨μ, ?_, ⟨O⟩⟩
  let C := actualBorderedInversePrecompositionAction P L M
  let : Finite (actualStabilizer P L C (O.centre 0)) := O.stabilizer_finite 0
  rw [actual_pants_orbifold_mass F O]
  exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.card_pos.ne')

end WP.V5.Local.BorderedWP

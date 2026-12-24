import Papers.WP.Proof.Local.BorderedWP.Representations

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BorderedWP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Statements

/-- Same reference cut stabilizers and actual physical matrix deformation as
the cusped FN specification, now on the mixed-end representation slice. -/
def PhysicalTwistRelation {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) {L : Fin n → ℝ}
    (i : Fin (pantsDimension g n)) (rho sigma : MarkedRepresentation P L) (t : ℝ) : Prop :=
  ∃ A : SL(2, ℝ),
    (SeparatingPresentation.{0} (D.sides i) ∧
      SeparatingTwistRelation (D.sides i) rho.val sigma.val A t) ∨
    (∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
      NonseparatingTwistRelation S rho.val sigma.val A t)

/-- Independently classical FN geometry, with no freely chosen deformation
action. The chart covers ALL actual mixed-admissible representations. -/
structure ClassicalFNCoordinates {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) (L : Fin n → ℝ) where
  physicalTwists : ∀ (rho : MarkedRepresentation P L) (i : Fin (pantsDimension g n)) (t : ℝ),
    ∃! sigma : MarkedRepresentation P L, PhysicalTwistRelation D i rho sigma t
  chart : MarkedClass P L ≃ₜ PositiveFNDomain g n
  actualLength : ∀ (rho : MarkedRepresentation P L) (i : Fin (pantsDimension g n)),
    (chart (toMarkedClass rho)).val.1 i = physicalLength (rho.val.hom (D.axis i).deck)
  actualTwist : ∀ (rho sigma : MarkedRepresentation P L) (i : Fin (pantsDimension g n)) (t : ℝ),
    PhysicalTwistRelation D i rho sigma t →
      (chart (toMarkedClass sigma)).val =
        ((chart (toMarkedClass rho)).val.1,
          fun j => (chart (toMarkedClass rho)).val.2 j + if j = i then t else 0)

/-- Fixed physical FN coordinate measure. A positive-length density cannot be
selected or reweighted through this definition. -/
def markedFNMeasure {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} {D : ReferencePants R P g} {L : Fin n → ℝ}
    (F : ClassicalFNCoordinates D L) : Measure (MarkedClass P L) :=
  (positiveCoordinateMeasure g n).map F.chart.symm

end WP.V5.Local.BorderedWP

import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Mathlib.MeasureTheory.Measure.Map

/-! A genuine ordinary FN coordinate specification on all actual marked
representations. Coordinates are pinned by actual lengths and the literal
cut-stabilizer/physical-matrix twist relations, with no arbitrary R^N action.
No chart or twist-realization inhabitant is supplied. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.FN
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

abbrev PositiveFNDomain (g n : ℕ) := ↥(fnPositiveCone g n)

def toMarkedClass {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (rho : MarkedRepresentation P) : MarkedClass P := Quot.mk _ rho

/-- An actual matrix-normalized deformation of the same marked group along
one actual reference cut. The alternatives are the concrete Bass--Serre cases. -/
def PhysicalTwistRelation {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g)
    (i : Fin (pantsDimension g n)) (rho sigma : MarkedRepresentation P) (t : ℝ) : Prop :=
  ∃ A : SL(2, ℝ),
    (SeparatingPresentation.{0} (D.sides i) ∧
      SeparatingTwistRelation (D.sides i) rho.val sigma.val A t) ∨
    (∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
      NonseparatingTwistRelation S rho.val sigma.val A t)

/-- Unconstructed classical realization of the literal physical twists on
all admissible representations. The relation, not a freely supplied action,
fixes the homomorphism on actual component subgroups and stable letters. -/
def PhysicalTwistsExist {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) : Prop :=
  ∀ (rho : MarkedRepresentation P) (i : Fin (pantsDimension g n)) (t : ℝ),
    ∃! sigma : MarkedRepresentation P, PhysicalTwistRelation D i rho sigma t

/-- Ordinary classical FN input. All marked representations are covered;
lengths and twists are tied to their actual PSL actions and reference cuts.
The twist-sign convention is the one explicitly fixed by GeodesicCut. -/
structure ClassicalFNCoordinates {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) where
  physicalTwists : PhysicalTwistsExist D
  chart : MarkedClass P ≃ₜ PositiveFNDomain g n
  actualLength : ∀ (rho : MarkedRepresentation P) (i : Fin (pantsDimension g n)),
    (chart (toMarkedClass rho)).val.1 i = physicalLength (rho.val.hom (D.axis i).deck)
  actualTwist : ∀ (rho sigma : MarkedRepresentation P) (i : Fin (pantsDimension g n)) (t : ℝ),
    PhysicalTwistRelation D i rho sigma t →
      (chart (toMarkedClass sigma)).val =
        ((chart (toMarkedClass rho)).val.1,
          fun j => (chart (toMarkedClass rho)).val.2 j + if j = i then t else 0)

/-- Fixed coordinate Lebesgue measure, pulled to the actual positive domain.
This is not an independently chosen density or volume-test field. -/
def positiveCoordinateMeasure (g n : ℕ) : Measure (PositiveFNDomain g n) :=
  (volume : Measure (FNCoordinateSpace g n)).comap Subtype.val

theorem fnPositiveCone_open (g n : ℕ) : IsOpen (fnPositiveCone g n) := by
  unfold fnPositiveCone
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)

theorem positiveCoordinateMeasure_map (g n : ℕ) :
    (positiveCoordinateMeasure g n).map (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) =
      (volume : Measure (FNCoordinateSpace g n)).restrict (fnPositiveCone g n) :=
  map_comap_subtype_coe (fnPositiveCone_open g n).measurableSet volume

/-- The marked measure is forced by the genuine FN chart. Identifying it
with a source's orbifold measure is a separate precise classical obligation. -/
def markedFNMeasure {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) : Measure (MarkedClass P) :=
  (positiveCoordinateMeasure g n).map F.chart.symm

end WP.V5.Local.FN

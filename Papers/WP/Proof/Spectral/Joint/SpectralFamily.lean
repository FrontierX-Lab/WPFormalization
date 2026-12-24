import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! Ordinary family realization data for fixed actual quotient graphs.
The group map is a parameter so a caller can supply the canonical source deck
map; it is not an independent random-surface model. No observable is supplied
as arbitrary data, and no v5 spectral law is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation

universe u
variable {Ω : Type u}

/-- A coherent lift of each already fixed actual PSL quotient. Existence is not
asserted. No measurability of the spin/lift choice is assumed. -/
structure LiftedFamily (group : Ω → SurfaceGroup) where
  lift : ∀ X, SL2Lift (Deck (group X))
  [discrete : ∀ X, DiscreteTopology (lift X).group]
  [free : ∀ X, IsCancelSMul (lift X).group ℍ]
  geometry : ∀ X, QuotientGeometrySpecification (group X)
  cofinite : ∀ X, IsCofinite (group X)
  graph : ∀ X, PartialSpectral.GraphSingleValued
    (ActualOperator.closedDifferentialGraph (lift X).group)

attribute [instance] LiftedFamily.discrete LiftedFamily.free

variable {group : Ω → SurfaceGroup} (F : LiftedFamily group)

theorem lift_area_univ (X : Ω) :
    ActualPDE.surfaceArea (F.lift X).group Set.univ = area (group X) Set.univ := by
  simpa only [Set.preimage_univ] using
    (liftForward_measurePreserving (group X) (F.lift X) (F.geometry X)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet

instance liftedFamily_finiteArea (X : Ω) :
    IsFiniteMeasure (ActualPDE.surfaceArea (F.lift X).group) := by
  constructor
  rw [lift_area_univ F X]
  exact lt_top_iff_ne_top.mpr (F.cofinite X).2

/-- Actual full-multiplicity low spectral measure of this same quotient. -/
def actualLowVariable (X : Ω) : Measure ActualOperator.LowEnergy :=
  ActualOperator.lowEnergyMeasure (F.lift X).group (F.graph X)

/-- True spectrum on the actual constants-perp part, with the same physical area. -/
def actualGapVariable (X : Ω) : ℝ :=
  ActualOperator.spectralGap (F.lift X).group (F.graph X)

def actualJointVariable (X : Ω) : Measure ActualOperator.LowEnergy × ℝ :=
  (actualLowVariable F X, actualGapVariable F X)

section Measurability
variable [MeasurableSpace Ω]

/-- Only ordinary Borel regularity of the already fixed actual observables.
This is a specification, not a constructed inhabitant or a limit-law assumption. -/
def SpectralObservableSpecification : Prop :=
  (∀ B : Set ActualOperator.LowEnergy, MeasurableSet B →
    Measurable (fun X : Ω => actualLowVariable F X B)) ∧
  Measurable (actualGapVariable F)

theorem actualLow_measurable (h : SpectralObservableSpecification F) :
    Measurable (actualLowVariable F) :=
  Measure.measurable_of_measurable_coe _ h.1

theorem actualJoint_measurable (h : SpectralObservableSpecification F) :
    Measurable (actualJointVariable F) :=
  (actualLow_measurable F h).prodMk h.2

end Measurability
end WP.V5.Task2.CriticalMoving.Joint

import Papers.WP.Proof.Local.ConformalWitness.CovolumeWindows.FiniteAreaFGSpecification
import Papers.WP.Proof.Geometry.CofiniteDeckGeneration
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! Finite-area finite generation of the literal projective surface group.
Only the separately registered classical coherent real lift is used. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG

/-- The actual finite Dirichlet comparisons generate on a coherent lift.
The measure-preserving quotient identification transfers the same finite
area, and the group equivalence transfers those generators. -/
theorem finite_area_finitelyGenerated :
    WP.V5.Local.ConformalWitness.CovolumeWindows.FiniteAreaFGTarget := by
  intro G hf
  let l := CoherentLift.classicalLift (Deck G) G.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l
  let : IsCancelSMul (Deck G) ℍ :=
    CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck G) l
  have hArea := (NativeQuotient.liftForward_measurePreserving G l).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at hArea
  have hLiftArea : OrbitSurface.area l.group univ ≠ ⊤ := hArea.trans_ne hf
  let : Group.FG l.group := cofinite_deck_finitelyGenerated l.group hLiftArea
  exact (Group.fg_iff_subgroup_fg (Deck G)).mp
    (Group.fg_of_surjective (f := l.equivalence.toMonoidHom) l.equivalence.surjective)

end WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG

import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! Full native physical core transport to the literal waist source.
The target metric uses the ALREADY CONSTRUCTED coherent SL lift of the actual
parabolic group; no classical choice of an F_s model enters its definition. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.QuotientConjugacyProof WP.External.HyperbolicPacking
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3}
    {x : Fin 1→ℝ} (hx : ∀ i, 0 < x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x))
    {S : QuotientSurface.{u}}
    (CS : CoreCoordinateRealization S (BorderedWP.markedImage rho))

/-- A fixed normal source core dictionary and the ACTUAL group conjugator
construct this complete native/core point isometry. -/
def nativeToWaistCore (C : PSL2)
    (hC : (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
      (sourceParabolicAtWaist (x 0) (hx 0)).val.group) :
    letI := metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0))
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift
        (sourceParabolicAtWaist (x 0) (hx 0)) (sourceCoherentLiftAtWaist (x 0) (hx 0)))
    S.Point ≃ᵢ CorePoint (sourceParabolicAtWaist (x 0) (hx 0)) := by
  let hF := WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift
    (sourceParabolicAtWaist (x 0) (hx 0)) (sourceCoherentLiftAtWaist (x 0) (hx 0))
  letI := metricSpaceFromSpecification (BorderedWP.markedImage rho) CS.geometry
  letI := metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0)) hF
  exact CS.pointIsometry.symm.trans (conjugateCoreIsometry (BorderedWP.markedImage rho)
    (sourceParabolicAtWaist (x 0) (hx 0)) C hC CS.geometry hF)

theorem nativeToWaistCore_measurePreserving (C : PSL2)
    (hC : (BorderedWP.markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=
      (sourceParabolicAtWaist (x 0) (hx 0)).val.group) :
    MeasurePreserving (nativeToWaistCore hx rho CS C hC) S.area
      (coreArea (sourceParabolicAtWaist (x 0) (hx 0))) := by
  let hF := WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift
    (sourceParabolicAtWaist (x 0) (hx 0)) (sourceCoherentLiftAtWaist (x 0) (hx 0))
  let := metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0)) hF
  let : TopologicalSpace (OrbitSurface (sourceParabolicAtWaist (x 0) (hx 0))) :=
    (metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0)) hF).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : BorelSpace (OrbitSurface (sourceParabolicAtWaist (x 0) (hx 0))) :=
    ⟨by
      change (inferInstance : MeasurableSpace (OrbitSurface (sourceParabolicAtWaist (x 0) (hx 0))))=
        @borel _ (metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0)) hF).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      rw [WP.V5.Local.Statements.quotient_native_topology]
      rfl⟩
  have hm := (nativeToWaistCore hx rho CS C hC).continuous.measurable
  refine ⟨hm,?_⟩
  rw [←CS.area_preserving.map_eq,Measure.map_map hm CS.area_preserving.measurable]
  have he : nativeToWaistCore hx rho CS C hC ∘ CS.point=
      conjugateCoreEquiv (BorderedWP.markedImage rho)
        (sourceParabolicAtWaist (x 0) (hx 0)) C hC := by
    funext z
    change conjugateCoreEquiv _ _ C hC (CS.point.symm (CS.point z))=_
    rw [CS.point.symm_apply_apply]
  rw [he]
  exact (conjugateCore_measurePreserving (BorderedWP.markedImage rho)
    (sourceParabolicAtWaist (x 0) (hx 0)) C hC CS.geometry hF).map_eq

include rho CS in
/-- The required source/native isometry and FULL area identity are conclusions.
The original source realization remains explicit; mere native numeric 021
labels are not enough to invoke this theorem. -/
theorem marked_native_two_cusp_core (pants : ReferencePants R P 0) :
    letI := metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0))
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift
        (sourceParabolicAtWaist (x 0) (hx 0)) (sourceCoherentLiftAtWaist (x 0) (hx 0)))
    ∃ e : S.Point ≃ᵢ CorePoint (sourceParabolicAtWaist (x 0) (hx 0)),
      MeasurePreserving e S.area (coreArea (sourceParabolicAtWaist (x 0) (hx 0))) := by
  obtain ⟨C,hC,_⟩:=marked_two_cusp_conjugacy R P pants x hx rho
  exact ⟨nativeToWaistCore hx rho CS C hC,nativeToWaistCore_measurePreserving hx rho CS C hC⟩

end WP.V5.Spectral.MarkedTwoCuspProof

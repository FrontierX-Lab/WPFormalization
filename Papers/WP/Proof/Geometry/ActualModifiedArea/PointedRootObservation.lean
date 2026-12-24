import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction
import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootMixture
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.RerootGHP

/-! The actual finite filled surfaces, observed in the same rooted
measured quotient in (N.5) and the deterministic NPS statement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal MatrixGroups

universe u v w

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {n : ℕ} (hs : WP.Stable 0 n)

/-- The original filled observation with the metric dictionary supplied. -/
def wpFilledProperGHPObservationWithMetricDictionary (h : SmoothCompactMetricTarget)
    (X : G.Moduli 0 n (fun _ => 0)) (p : FilledWPSphere W hs X) : ProperGHP :=
  toProperGHP (actualPointed ((W.typeData 0 n hs).sourceCusps X) h p)

theorem measurable_wpFilledProperGHPObservationWithMetricDictionary (h : SmoothCompactMetricTarget) :
    MeasurableFilledState W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h) := by
  intro X
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  let p₀ := oldPoint C.lift.group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group UpperHalfPlane.I)
  exact measurable_reroot_toProperGHP (actualPointed C h p₀)

/-- The original filled metric and its new volume in the actual proper
GHP quotient, with the same root for the old and new-area observations. -/
def wpFilledProperGHPObservation (X : G.Moduli 0 n (fun _ => 0))
    (p : FilledWPSphere W hs X) : ProperGHP :=
  toProperGHP (sourcePointed ((W.typeData 0 n hs).sourceCusps X) p)

theorem measurable_wpFilledProperGHPObservation :
    MeasurableFilledState W hs (wpFilledProperGHPObservation W hs) := by
  intro X
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  let p₀ := oldPoint C.lift.group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group UpperHalfPlane.I)
  exact measurable_reroot_toProperGHP (sourcePointed C p₀)

/-- The deterministic NPS source and the exact WP mixture use
precisely the same uniform new-area rooted law on each filled sphere. -/
theorem areaRootLaw_wpFilledProperGHPObservation (hn : 3 ≤ n)
    (X : G.Moduli 0 n (fun _ => 0)) (p₀ : FilledWPSphere W hs X) :
    areaRootLaw (sourcePointed ((W.typeData 0 n hs).sourceCusps X) p₀) =
      (wpUniformNewRootLaw W hn hs (wpFilledProperGHPObservation W hs)
        (measurable_wpFilledProperGHPObservation W hs) X : Measure ProperGHP) := by
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  let M := sourcePointed C p₀
  change areaRootLaw M = _
  rw [areaRootLaw, Measure.map_smul _ (measurable_reroot_toProperGHP M).aemeasurable]
  rw [wpUniformNewRootLaw]
  change (areaMeasure (actualWeight C) univ)⁻¹ •
      (areaMeasure (actualWeight C)).map (wpFilledProperGHPObservation W hs X) =
    (newFilledRootKernel W hs (wpFilledProperGHPObservation W hs) X univ)⁻¹ •
      newFilledRootKernel W hs (wpFilledProperGHPObservation W hs) X
  rw [new_filled_root_mass W hs _ (measurable_wpFilledProperGHPObservation W hs)]
  rfl

end WP.V5.Spectral.ModifiedArea

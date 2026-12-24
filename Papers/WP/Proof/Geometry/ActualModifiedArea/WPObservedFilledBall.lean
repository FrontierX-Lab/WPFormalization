import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeObservedFilledBall
import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootObservation
import Papers.WP.Proof.Local.Targets.WPBallDefinitions

/-! Store the deterministic locality conclusion in the exact two observation
functions used by the area-rooted WP ball laws and by the filled root laws. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.Statements
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightArea
open WP.V5.MeasuredGeometry

universe v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W : ClassicalWPSource SB)

/-- The exact filled ball observation is Borel as a function of the root
on each original WP sphere. -/
theorem measurable_wpFilledBallObservation {n : ℕ} (hs : WP.Stable 0 n) (R : ℝ≥0) :
    MeasurableFilledState W hs (fun X p => measuredBall (wpFilledProperGHPObservation W hs X p) R) := by
  intro X
  exact (measurable_properClosedBall R).comp (measurable_wpFilledProperGHPObservation W hs X)

/-- On original WP source points with bounded old cusp depth, agreement of
the old WP ball observations forces agreement of the filled observations
used in the original old/new area root laws. The two surfaces and their
cusp counts are arbitrary and may differ. -/
theorem wp_filled_ball_eq_of_sourcePointBall_eq (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧
    ∀ (J : QuotientClassicalGeometry) {n m : ℕ} (hs : WP.Stable 0 n) (ht : WP.Stable 0 m)
      (X : G.Moduli 0 n (fun _ => 0)) (Y : G.Moduli 0 m (fun _ => 0))
      (p : (A.model 0 n X).surface.Point) (q : (A.model 0 m Y).surface.Point) (r : ℝ≥0),
    let C := (W.typeData 0 n hs).sourceCusps X
    let D := (W.typeData 0 m ht).sourceCusps Y
    letI : DiscreteTopology C.lift.group := C.discrete
    letI : IsCancelSMul C.lift.group ℍ := C.free
    letI : DiscreteTopology D.lift.group := D.discrete
    letI : IsCancelSMul D.lift.group ℍ := D.free
    let x := (liftEquiv _ C.lift).symm (SB.pointIsometry 0 n hs X p)
    let y := (liftEquiv _ D.lift).symm (SB.pointIsometry 0 m ht Y q)
    r₀ ≤ r → x ∈ rootDepthCore C τ → y ∈ rootDepthCore D τ →
    sourcePointBall SB J 0 n hs X r p = sourcePointBall SB J 0 m ht Y r q →
    measuredBall (wpFilledProperGHPObservation W hs X (oldPoint C.lift.group x)) R =
      measuredBall (wpFilledProperGHPObservation W ht Y (oldPoint D.lift.group y)) R := by
  obtain ⟨r₀,hr₀,hLocal⟩ := actual_filled_ball_eq_of_native_quotientBallAt_eq R τ hτ
  refine ⟨r₀,hr₀,?_⟩
  intro J n m hs ht X Y p q r C D
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : DiscreteTopology D.lift.group := D.discrete
  let : IsCancelSMul D.lift.group ℍ := D.free
  intro x y hr hx hy hOld
  obtain ⟨o,ho⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective C.lift.group x
  obtain ⟨z,hz⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective D.lift.group y
  have hp : WP.V5.Local.Representation.projection (SB.group 0 n hs X) o = SB.pointIsometry 0 n hs X p :=
    (congrArg (liftEquiv _ C.lift) ho).trans ((liftEquiv _ C.lift).apply_symm_apply _)
  have hq : WP.V5.Local.Representation.projection (SB.group 0 m ht Y) z = SB.pointIsometry 0 m ht Y q :=
    (congrArg (liftEquiv _ D.lift) hz).trans ((liftEquiv _ D.lift).apply_symm_apply _)
  have hBall : quotientBallAt J (SB.group 0 n hs X) (WP.V5.Local.Representation.projection _ o) r =
      quotientBallAt J (SB.group 0 m ht Y) (WP.V5.Local.Representation.projection _ z) r := by
    rw [hp,hq]
    exact hOld
  have h := hLocal J (SB.group 0 n hs X) (SB.group 0 m ht Y) n m C D o z r hr
    (ho ▸ hx) (hz ▸ hy) hBall
  rw [ho,hz] at h
  change measuredBall (toProperGHP (sourcePointed C (oldPoint C.lift.group x))) R =
    measuredBall (toProperGHP (sourcePointed D (oldPoint D.lift.group y))) R
  rw [measuredBall_mk,measuredBall_mk]
  exact h

end WP.V5.Spectral.ModifiedArea

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGenus
import Papers.WP.Proof.Geometry.ActualCoreSingularEulerArea

/-! The actual marked image area computes the Euler characteristic before capping. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.StandardOrientable WP.Topology WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.FilledComplex Surface.Capping

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀



theorem finite_area : OrbitSurface.area Δ₀ univ ≠ ⊤ := by
  let m := completeMarking ρ
  let Γ : CofiniteSurfaceGroup := ⟨G₀, m.property.cofinite⟩
  let l := classicalLift (Deck G₀) (G₀).property.2
  let : DiscreteTopology l.group := discreteLinear G₀
  let : IsCancelSMul l.group ℍ := freeLinear G₀
  exact actual_reference_native_finite_area Γ l

theorem image_area : (OrbitSurface.area Δ₀ univ).toReal / 2 =
    ((n : ℝ) - (singularEuler (CompleteSurface G₀) : ℝ)) * Real.pi := by
  let m := completeMarking ρ
  let Γ : CofiniteSurfaceGroup := ⟨G₀, m.property.cofinite⟩
  have hc : singularEuler (CompleteSurface G₀) = singularEuler (OrbitSurface Δ₀) + n :=
    cap_euler Γ (markedImagePeripheral m)
  have he : (OrbitSurface.area Δ₀ univ).toReal =
      -2 * Real.pi * (singularEuler (OrbitSurface Δ₀) : ℝ) :=
    RationalActualCoreEuler.toReal_area_euler Δ₀ (finite_area ρ)
  rw [he, hc]
  push_cast
  ring

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

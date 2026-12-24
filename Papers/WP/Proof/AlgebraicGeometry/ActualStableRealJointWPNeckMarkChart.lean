import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkSmooth

/-! Continuity of the joint coordinates implies continuity of the marked class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



variable {g : ℕ} {D : ReferencePants R P g} (N : ClassicalFNCoordinates D 0)
local notation "X₀" => BorderedWP.MarkedClass P 0
theorem chart_continuous {u : ℂ → X₀} (h : ContDiffAt ℝ 1 (coords N ∘ u) 0) :
    ContinuousAt u 0 := by
  have hd : Continuous (split g n) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · exact continuous_apply (Physical.ordered (WP.dimension g n) (.inl i))
    · exact continuous_apply (Physical.ordered (WP.dimension g n) (.inr i))
  have hc : ContinuousAt (fun t => (N.chart (u t)).val) 0 := by
    simpa only [coords,Function.comp_def,MeasurableEquiv.apply_symm_apply] using
      hd.continuousAt.comp h.continuousAt
  exact N.chart.isInducing.continuousAt_iff.mpr
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc)

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

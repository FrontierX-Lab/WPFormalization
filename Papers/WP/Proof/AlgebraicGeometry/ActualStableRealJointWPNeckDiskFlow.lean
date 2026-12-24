import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskEndpoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTurn

/-! Recognize one normalized period as the physical twist orbit endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods Physical Physical.Origin Reflection
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {g : ℕ} {P : PeripheralSystem R.val n} (D : ReferencePants R P g)
    (j : Fin (WP.dimension g n)) (u : BorderedWP.MarkedRepresentation P 0)
local notation "a₀" => D.axis j
local notation "s₀" => D.sides j
local notation "Γ" => BorderedWP.markedImage u
local notation "f₀" => markedReferenceDeckEquiv u
local notation "R₁" =>
  (Subtype.mk Γ (FN.Admissible.cofinite (Subtype.property (completeMarking u)))
    : CofiniteSurfaceGroup)
local notation "P₁" => WPSource.markedImagePeripheral (completeMarking u)
local notation "p₁" => referenceProjection (R₁)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0

open Physical.Surgery

theorem recognize_turn (F : BorderedWP.ClassicalFNCoordinates D 0)
    (X Y : BorderedWP.MarkedClass P 0) (h : waist D Y = waist D X)
    (ht : ∀ i, raw F Y i / cuff D i Y = raw F X i / cuff D i X + if i = j then 1 else 0) :
    Y = waistTurn F j 1 X := by
  apply F.chart.injective
  apply Subtype.ext
  rw [waistTurn_chart]
  apply Prod.ext
  · funext i
    change (F.chart Y).val.1 i = (F.chart X).val.1 i
    rw [chart_length,chart_length]
    exact congrFun h i
  funext i
  change raw F Y i = raw F X i + if i = j then (1 : ℝ) * cuff D j X else 0
  have hx : 0 < cuff D i X := ((F.chart X).property i).trans_eq (chart_length F X i)
  have hy : cuff D i Y = cuff D i X := congrFun h i
  have he := ht i
  rw [hy] at he
  have hh := congrArg (fun r : ℝ => r * cuff D i X) he
  simp only [add_mul,div_mul_cancel₀ _ hx.ne'] at hh
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl] at hh ⊢
    exact hh
  simpa only [ite_eq_right hi,zero_mul] using hh

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

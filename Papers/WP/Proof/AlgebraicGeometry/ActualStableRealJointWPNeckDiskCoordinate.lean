import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianMonodromy

/-! A continuous extension of the inner disk coordinate for lifting paths. -/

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

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


include E hφ in
theorem coordinate_exists :
    ∃ f : C(M,ℂ), ∀ z, ‖z‖ ≤ 2 → f (φ z) = z := by
  let _ : CompactSpace M := by
    let _ := reference_compact R
    exact E.compactSpace
  let D := closedBall (0 : ℂ) 2
  let b : C(D,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have he := (hφ.continuous.comp b.continuous).isClosedEmbedding
    (hφ.injective.comp (show Injective b from Subtype.val_injective))
  obtain ⟨f,hf⟩ := ContinuousMap.exists_extension he b
  exact ⟨f,fun z hz => DFunLike.congr_fun hf (⟨z,mem_closedBall_zero_iff.mpr hz⟩ : D)⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

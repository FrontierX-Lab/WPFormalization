import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPSL

/-! Distinguished reference centres and projection on the filled reference surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

def referenceCentre (i : Fin n) : CompleteSurface R.val := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  exact newPoint Δ₀ (peripheralCuspClassEquiv R.val L₀ P i)

theorem referenceCentre_injective : Function.Injective (referenceCentre P) := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  intro i j h
  exact (peripheralCuspClassEquiv R.val L₀ P).injective (Sum.inr.inj h)

def referenceProjection (R : CofiniteSurfaceGroup) (z : ℍ) : CompleteSurface R.val :=
  oldPoint (linearGroup R.val) (OrbitSurface.projection (linearGroup R.val) z)

variable (R) in
theorem projection_local : IsLocalHomeomorph (referenceProjection R) :=
  (oldPoint_isOpenEmbedding Δ₀).isLocalHomeomorph.comp
    (OrbitSurface.projection_isCoveringMap Δ₀).isLocalHomeomorph

theorem projection_deck (a : Deck R.val) (z : ℍ) :
    referenceProjection R ((a : PSL2) • z) = referenceProjection R z := by
  let b := (L₀).equivalence.symm a
  have h : ((b : SL(2, ℝ)) • z) = (a : PSL2) • z := by
    rw [← lift_action (Deck R.val) L₀ b]
    exact congrArg (fun x : Deck R.val => (x : PSL2) • z) ((L₀).equivalence.apply_symm_apply a)
  rw [← h]
  apply congrArg (oldPoint Δ₀)
  symm
  exact (OrbitSurface.projection_eq_iff Δ₀ _ _).mpr ⟨b, rfl⟩

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

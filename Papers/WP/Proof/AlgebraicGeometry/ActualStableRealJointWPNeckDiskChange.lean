import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskAxis

/-! A genuine geometric re-marking of the image pulls back through holonomy. -/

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

open WP.V5.Local.MarkedReference

theorem pull_change (C : MulAut (Deck Γ))
    (hC : GeometricMarkingChange (R := R₁) (P₁) C) :
    ∃ A : MulAut Word, GeometricMarkingChange P A ∧ ∀ d, f₀ (A d) = C (f₀ d) := by
  obtain ⟨F,hF,he⟩ := u.property.marking
  obtain ⟨hc,L,hL,hc'⟩ := hC
  let A := (f₀).trans (C.trans (f₀).symm)
  have hA (d) : f₀ (A d) = C (f₀ d) := (f₀).apply_symm_apply _
  have hE (d : Word) (z : ℍ) : F ((d : PSL2) • z) = (f₀ d : PSL2) • F z := he _ _
  refine ⟨A,⟨?_,F.trans (L.trans F.symm),
    plane_isotopicToIdentity_composition hF
      (plane_isotopicToIdentity_composition hL (plane_isotopicToIdentity_symm hF)),?_⟩,hA⟩
  · intro j
    obtain ⟨d,hd⟩ := hc j
    refine ⟨(f₀).symm d,(f₀).injective ?_⟩
    rw [hA,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
    exact hd
  intro b z
  apply F.injective
  change F (F.symm (L (F ((b : PSL2) • z)))) = F ((A b : PSL2) • F.symm (L (F z)))
  rw [F.apply_symm_apply,hE,hE,hc',F.apply_symm_apply,hA]

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskChange

/-! The actual lifted endpoint changes the marked representation by the measured period. -/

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

omit [T2Space M]
set_option maxHeartbeats 680000 in
-- Keep both deck actions in view through the geometric comparison.
theorem physical_endpoint
    (K : CompleteSurface Γ ≃ₜ M) (J : M ≃ₜ M) (l : ℍ ≃ₜ ℍ) (i : Fin n)
    (hJ : ∀ i, ⇑J =ᶠ[𝓝 (K (markedCentre u i))] id)
    (hl : ∀ z, K (p₁ (l z)) = J (K (p₁ z)))
    (hL : ∀ d ∈ componentStabilizer (a₀) (s₀).left,
      ∀ z, l (u.val.hom d • z) = u.val.hom d • l z)
    (hR : ∀ d ∈ componentStabilizer (a₀) (s₀).right,
      ∀ z, l (u.val.hom d • z) = u.val.hom ((a₀).deck⁻¹ * d * (a₀).deck) • l z) :
      ∃ A : MulAut Word, GeometricMarkingChange P A ∧
        ∃ v : Raw, toModuli u = toModuli v ∧ (∀ d, v.val.hom d = u.val.hom (A d)) ∧
          (∀ d z, l (u.val.hom d • z) = v.val.hom d • l z) ∧
          ∀ (B : BorderedWP.ClassicalFNCoordinates D 0) (e : MulAut Word) (κ : Raw → Raw)
            (hκ : ∀ (r : Raw) b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b))),
            CuffReversal D e →
              let X := classReflection e κ hκ (toMarkedClass u)
              let Y := classReflection e κ hκ (toMarkedClass v)
              waist D Y = waist D X ∧ ∀ i,
                raw B Y i / cuff D i Y = raw B X i / cuff D i X + if i = j then 1 else 0 := by
  obtain ⟨C,hC,he⟩ := deck_change (R := R₁) (P₁) K J l hJ hl i
  obtain ⟨A,hA,h⟩ := pull_change u C hC
  have hAct (d : Word) (z : ℍ) : l (u.val.hom d • z) = u.val.hom (A d) • l z := by
    change l ((f₀ d : PSL2) • z) = (f₀ (A d) : PSL2) • l z
    rw [h,he]
  have hk {d t : Word} (ht : ∀ z, l (u.val.hom d • z) = u.val.hom t • l z) :
      A d = t := by
    apply (f₀).injective
    rw [h]
    exact change_identified (R := R₁) l C he ht
  obtain ⟨v,hm,hv,hp⟩ := period_change P D j A
    (fun d hd => hk (hL d hd)) (fun d hd => hk (hR d hd)) hA u
  exact ⟨A,hA,v,hm,hv,fun d z => by rw [hv,hAct],hp⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

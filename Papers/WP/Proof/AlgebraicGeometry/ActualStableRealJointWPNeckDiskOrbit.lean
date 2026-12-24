import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskFlow

/-! Identify the disk meridian endpoint with time one in the normalized twist flow. -/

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

local notation "D₀" => ball (0 : ℂ) 1
variable [ChartedSpace ℂ M]
    (K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (BorderedWP.markedImage u))
    (hι : InjOn φ (ball (0 : ℂ) 1))
    (hω : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
    {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (hy' : y ≠ 0)
    (i₀ i₁ : Fin n) (h₀ : K (φ 0) = markedCentre u i₀) (h₁ : K (φ y) = markedCentre u i₁)
    (hpair : ∀ z ∈ ball (0 : ℂ) 1, ∀ i, K (φ z) = markedCentre u i → z = 0 ∨ z = y)
local notation "q₀" => u.val.hom (PSLAxis.deck (a₀))
local notation "X₀" => K.symm ∘ (p₁)

include hι hω hy hy' h₀ h₁ hpair
theorem physical_orbit
    (hmin : ∀ z : ℍ, dist z ((q₀) • z) = physicalLength (q₀) → X₀ z ∈ φ '' D₀) :
    ∃ (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (J : ℝ → M ≃ₜ M)
      (l : ℍ ≃ₜ ℍ),
      w (circleParam 0) = y ∧ (∀ z, w z ∈ D₀) ∧ turn w hc hn = 1 ∧
      Continuous (fun u : ℝ × M => J u.1 u.2) ∧ (∀ x, J 0 x = x) ∧
      (∀ t, J t (φ y) = φ (w (circleParam t))) ∧
      (∀ i, K.symm (markedCentre u i) ≠ φ y → ∀ t,
        J t (K.symm (markedCentre u i)) = K.symm (markedCentre u i)) ∧
      (∀ i, ⇑(J 1) =ᶠ[𝓝 (K.symm (markedCentre u i))] id) ∧
      (∀ z, X₀ (l z) = J 1 (X₀ z)) ∧
      ∃ A : MulAut Word, GeometricMarkingChange P A ∧
        ∃ v : Raw, toModuli u = toModuli v ∧ (∀ d, v.val.hom d = u.val.hom (A d)) ∧
          (∀ d z, l (u.val.hom d • z) = v.val.hom d • l z) ∧
          ∀ (B : BorderedWP.ClassicalFNCoordinates D 0) (e : MulAut Word) (κ : Raw → Raw)
            (hκ : ∀ (r : Raw) b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b))),
            CuffReversal D e →
              let X := classReflection e κ hκ (toMarkedClass u)
              let Y := classReflection e κ hκ (toMarkedClass v)
              Y = Physical.Surgery.waistTurn B j 1 X := by
  obtain ⟨w,hc,hw,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hfinal,hL,
      A,hA,v,hm,hv,he,hF⟩ :=
    physical_twist φ D j u K hι hω hy hy' i₀ i₁ h₀ h₁ hpair hmin
  refine ⟨w,hc,hw,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hfinal,hL,
    A,hA,v,hm,hv,he,?_⟩
  intro B e κ hκ h
  obtain ⟨hl,ht⟩ := hF B e κ hκ h
  exact recognize_turn D j B _ _ hl ht

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

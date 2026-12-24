import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskPeriod

/-! The physical meridian and the normalized Fenchel–Nielsen period have the same sign. -/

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

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods Reflection Filling.Developing.Mirror
open WP.Geometry.HyperbolicModel
local notation "π₀" => OrbitSurface.projection (Δ₀)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0

open OpenPartialHomeomorph IsManifold
local notation "D₀" => ball (0 : ℂ) 1
local notation "b₀" => (univUnitBall : OpenPartialHomeomorph ℂ ℂ)

variable [ChartedSpace ℂ M]
variable (hι : InjOn φ (ball (0 : ℂ) 1))
    (hω : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
variable (F : ℍ ≃ₜ ℍ) (ho : IsotopicToIdentity F)
    (ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))


variable {g : ℕ} (D : ReferencePants R P g) (j : Fin (WP.dimension g n))
local notation "a₀" => D.axis j
local notation "s₀" => D.sides j
local notation "ψ" => φ ∘ b₀

variable (haxis : ∀ u : I,
    E (referenceProjection R ((D.axis j).axis (u.val * (D.axis j).period))) ∈
      φ '' ball (0 : ℂ) 1)

variable {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (hy' : y ≠ 0)
    (h₀ : φ 0 ∉ range (E ∘ referenceProjection R)) (h₁ : φ y ∉ range (E ∘ referenceProjection R))
    (hpair : ∀ z ∈ ball (0 : ℂ) 1, φ z ∉ range (E ∘ referenceProjection R) → z = 0 ∨ z = y)

include hι hω ho ha haxis hy hy' h₀ h₁ hpair in
theorem disk_twist :
    ∃ (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (J : ℝ → M ≃ₜ M)
      (l : ℍ ≃ₜ ℍ),
      w (circleParam 0) = y ∧ (∀ z, w z ∈ D₀) ∧ turn w hc hn = 1 ∧
      Continuous (fun u : ℝ × M => J u.1 u.2) ∧ (∀ x, J 0 x = x) ∧
      (∀ t, J t (φ y) = φ (w (circleParam t))) ∧
      (∀ i, E (referenceCentre P i) ≠ φ y → ∀ t,
        J t (E (referenceCentre P i)) = E (referenceCentre P i)) ∧
      (∀ i, ⇑(J 1) =ᶠ[𝓝 (E (referenceCentre P i))] id) ∧
      (∀ z, p (l z) = J 1 (p z)) ∧
      ∃ A : MulAut Word, GeometricMarkingChange P A ∧
        (∀ (b : Word) z, l ((b : PSL2) • z) = (A b : PSL2) • l z) ∧
        ∀ u : Raw, ∃ v : Raw, toModuli u = toModuli v ∧ (∀ b, v.val.hom b = u.val.hom (A b)) ∧
          ∀ (B : BorderedWP.ClassicalFNCoordinates D 0) (e : MulAut Word) (κ : Raw → Raw)
            (hκ : ∀ (r : Raw) b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b))),
            CuffReversal D e →
              let X := classReflection e κ hκ (toMarkedClass u)
              let Y := classReflection e κ hκ (toMarkedClass v)
              waist D Y = waist D X ∧ ∀ i,
                raw B Y i / cuff D i Y = raw B X i / cuff D i X + if i = j then 1 else 0 := by
  obtain ⟨w,hc,hn,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hfinal,hl,hleft,hright⟩ :=
    disk_meridian P E φ hι hω F ho ha D j haxis hy hy' h₀ h₁ hpair
  obtain ⟨i,_⟩ : ∃ i, φ 0 = E (referenceCentre P i) := by
    by_contra! h
    exact h₀ ((reference_range P E _).mp h)
  obtain ⟨A,hA,he⟩ := deck_change P E (J 1) l hfinal hl i
  exact ⟨w,hc,hn,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hfinal,hl,A,hA,he,
    period_change P D j A (fun b hb => change_identified l A he (hleft b hb))
      (fun b hb => change_identified l A he (hright b hb)) hA⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

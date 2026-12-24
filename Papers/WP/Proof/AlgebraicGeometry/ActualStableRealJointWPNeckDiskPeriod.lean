import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskRegistry

/-! The label-preserving action is the unit translation on twist coordinates. -/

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

variable (J : M ≃ₜ M) (l : ℍ ≃ₜ ℍ)
    (hfinal : ∀ i, ⇑J =ᶠ[𝓝 (E (referenceCentre P i))] id)
    (hl : ∀ z, E (referenceProjection R (l z)) = J (E (referenceProjection R z)))


theorem change_identified (A : MulAut Word)
    (he : ∀ (b : Word) z, l ((b : PSL2) • z) = (A b : PSL2) • l z)
    {b d : Word} (hb : ∀ z, l ((b : PSL2) • z) = (d : PSL2) • l z) :
    A b = d := by
  apply Subtype.ext
  apply WP.V5.IntrinsicLift.psl_eq_of_agree_open _ _ univ isOpen_univ univ_nonempty
  intro z _
  obtain ⟨x,rfl⟩ := l.surjective z
  exact (he b x).symm.trans (hb x)

variable (A : MulAut (Deck R.val))
    (hl' : ∀ b ∈ componentStabilizer (D.axis j) (D.sides j).left, A b = b)
    (hr' : ∀ b ∈ componentStabilizer (D.axis j) (D.sides j).right,
      A b = (D.axis j).deck⁻¹ * b * (D.axis j).deck)

include hl' hr' in
theorem period_change (hA : GeometricMarkingChange P A) (u : Raw) :
    ∃ v : Raw, toModuli u = toModuli v ∧ (∀ b, v.val.hom b = u.val.hom (A b)) ∧
      ∀ (B : BorderedWP.ClassicalFNCoordinates D 0) (e : MulAut Word) (κ : Raw → Raw)
        (hκ : ∀ (r : Raw) b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b))),
        CuffReversal D e →
          let X := classReflection e κ hκ (toMarkedClass u)
          let Y := classReflection e κ hκ (toMarkedClass v)
          waist D Y = waist D X ∧
            ∀ i, raw B Y i / cuff D i Y = raw B X i / cuff D i X + if i = j then 1 else 0 := by
  obtain ⟨v,hm,hv⟩ := change_rule P A hA u
  refine ⟨v,hm,hv,fun B e κ hκ h => signed_meridian B j u v 1 ?_ ?_ e κ hκ h⟩
  · intro b hb
    rw [hv,hl' b hb,inv_one,one_mul,mul_one]
  intro b hb
  rw [hv,hr' b hb,inv_one,one_mul,mul_one]

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

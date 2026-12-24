import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyMap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCapped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourReadout

/-! Keeping the marked developing projection under a moving fourth point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

def BasedPlane (D : U₄) [Smooth D.prestable.projection] (E : Cₛ ≃ₜ Surface h₄ D)
    (L : ℍ ≃ₜ ℍ) :=
  (∀ j, E (referenceCentre (P₄) j) = marked h₄ j) ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ π₀) ∘ L.symm)

theorem based_endpoint (C D : U₄) [Smooth C.prestable.projection]
    [Smooth D.prestable.projection] (E : Cₛ ≃ₜ Surface h₄ C)
    (he : ∀ j, E (referenceCentre (P₄) j) = marked h₄ j)
    (hE : ∀ j, ∀ᶠ w in 𝓝 (referenceCentre (P₄) j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w)
    (J : Surface h₄ C ≃ₜ Surface h₄ D)
    (hj : ∀ j, J (marked h₄ j) = marked h₄ j ∧
      ∀ᶠ u in 𝓝 (marked h₄ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J u) :
    ∃ (r : Raw) (L : ℍ ≃ₜ ℍ), UniformizedBy h₄ D r ∧ Equivariant h₄ L r ∧
      BasedPlane D (E.trans J) L := by
  have he' (j) : (E.trans J) (referenceCentre (P₄) j) = marked h₄ j := by
    rw [Homeomorph.trans_apply, he, (hj j).1]
  have hE' (j) : ∀ᶠ w in 𝓝 (referenceCentre (P₄) j),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E.trans J) w := by
    have h := (hj j).2
    rw [← he j] at h
    filter_upwards [hE j, E.continuous.continuousAt.eventually h] with w hw hw'
    exact hw'.comp w hw
  obtain ⟨r, L, hL, hf, hu⟩ := based h₄ D (E.trans J) he' hE'
  exact ⟨r, L, hu, hL, he', hf⟩

theorem BasedPlane.rotate (D : U₄) [Smooth D.prestable.projection] {E : Cₛ ≃ₜ Surface h₄ D}
    {L : ℍ ≃ₜ ℍ} (h : BasedPlane D E L) (T : SL₂) :
    BasedPlane D E (L.trans (Homeomorph.smul T)) := by
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => T⁻¹ • z) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ T⁻¹) (by simp)
  exact ⟨h.1, h.2.comp hs⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBasedPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMovingMany
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiFiniteDensity

/-! Anchored uniformization for any stable number of rational markings. -/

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

namespace Many

variable {n : ℕ} (h : 2 < 2 * 0 + n)
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n h
local notation "Pₙ" => actualWPPeripheral 0 n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

def BasedPlane (D : Uₙ) [Smooth D.prestable.projection] (E : Cₛ ≃ₜ Surface h D)
    (L : ℍ ≃ₜ ℍ) :=
  (∀ j, E (referenceCentre (Pₙ) j) = marked h j) ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ π₀) ∘ L.symm)

theorem based_endpoint (C D : Uₙ) [Smooth C.prestable.projection]
    [Smooth D.prestable.projection] (E : Cₛ ≃ₜ Surface h C)
    (he : ∀ j, E (referenceCentre (Pₙ) j) = marked h j)
    (hE : ∀ j, ∀ᶠ w in 𝓝 (referenceCentre (Pₙ) j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w)
    (J : Surface h C ≃ₜ Surface h D)
    (hj : ∀ j, J (marked h j) = marked h j ∧
      ∀ᶠ u in 𝓝 (marked h j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J u) :
    ∃ (r : Raw) (L : ℍ ≃ₜ ℍ), UniformizedBy h D r ∧ Equivariant h L r ∧
      BasedPlane h D (E.trans J) L := by
  have he' (j) : (E.trans J) (referenceCentre (Pₙ) j) = marked h j := by
    rw [Homeomorph.trans_apply, he, (hj j).1]
  have hE' (j) : ∀ᶠ w in 𝓝 (referenceCentre (Pₙ) j),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E.trans J) w := by
    have h := (hj j).2
    rw [← he j] at h
    filter_upwards [hE j, E.continuous.continuousAt.eventually h] with w hw hw'
    exact hw'.comp w hw
  obtain ⟨r, L, hL, hf, hu⟩ := based h D (E.trans J) he' hE'
  exact ⟨r, L, hu, hL, he', hf⟩

theorem BasedPlane.rotate (D : Uₙ) [Smooth D.prestable.projection] {E : Cₛ ≃ₜ Surface h D}
    {L : ℍ ≃ₜ ℍ} (hb : BasedPlane h D E L) (T : SL₂) :
    BasedPlane h D E (L.trans (Homeomorph.smul T)) := by
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => T⁻¹ • z) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ T⁻¹) (by simp)
  exact ⟨hb.1, hb.2.comp hs⟩


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

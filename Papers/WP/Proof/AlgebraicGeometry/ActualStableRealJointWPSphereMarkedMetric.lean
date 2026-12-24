import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreHyperbolic

/-! The calibrated universal covering computes the actual marked hyperbolic metric. -/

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

open WP.Geometry.HyperbolicModel
variable {D : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) 0 4}
  [Smooth D.prestable.projection] {U : ℍ ≃ₜ ℍ}
variable {E : Cₛ ≃ₜ Surface h₄ D}
  (V₀ : UniformizesCurves h₄)
local notation "Γ₀" => linearGroup (markedImage (Classical.choose (V₀ D)))
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ₀)

theorem BasedPlane.read (h : BasedPlane D E U) :
    ∃ A : SL₂, ∀ z, develop h₄ V₀ D (E (π₀ (U.symm z))) = oldPoint Γ₀ (π₁ (A • z)) := by
  let K := develop h₄ V₀ D
  let L := E.trans K.toHomeomorph
  have he : range (oldPoint Γ₀) = range (L ∘ π₀) := by
    ext y
    change Ordinary (markedImage (V₀ D).choose) y ↔ y ∈ range (L ∘ π₀)
    rw [ordinary_iff, ← reference_range (P₄) L y]
    have hh (j) : L (referenceCentre (P₄) j) = markedCentre (V₀ D).choose j := by
      change develop h₄ V₀ D (E (referenceCentre (P₄) j)) = _
      rw [h.1, develop_mark]
    simp only [hh]
  obtain ⟨H, hh⟩ := plane_range (π₁) (oldPoint Γ₀) (reference_cover (R₄) L)
    (OrbitSurface.projection_isCoveringMap Γ₀) (OrbitSurface.projection_surjective Γ₀)
    (oldPoint_isOpenEmbedding Γ₀).isEmbedding he
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (K ∘ (E ∘ π₀) ∘ U.symm) :=
    (K.contMDiff.of_le (by simp)).comp h.2
  obtain ⟨a, ha⟩ := marked_rigid Γ₀ (U.symm.trans H) _ hk fun z => hh (U.symm z)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective a
  refine ⟨A, fun z => ?_⟩
  have hw : H (U.symm z) = A • z := (ha z).trans (by rw [← hA]; rfl)
  exact (hh (U.symm z)).trans (by rw [hw])

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPantsPeripheral

/-! On a returning cuff the two physical translations produce the stable letter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise
open WP.Geometry.HyperbolicModel.Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicBoundary
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



variable {Γ : SurfaceGroup} {a : PSLAxis Γ} (S : CutSides a) (d e : Deck Γ)

theorem separating_regions {U V : Set ℍ}
    (hl : componentRegion a S.left = d • U)
    (hr : componentRegion a S.right = e • V)
    (hd : ∀ b : Deck Γ, b • U ≠ V) :
    IsSeparatingCut S := by
  intro b h
  change b • componentRegion a S.left = componentRegion a S.right at h
  apply hd (e⁻¹ * b * d)
  rw [mul_smul,mul_smul,← hl,h,hr,inv_smul_smul]

theorem returning_letter {U : Set ℍ}
    (hl : componentRegion a S.left = d • U)
    (hr : componentRegion a S.right = e • U) :
    ∃ N : NonseparatingSides S, N.stableLetter = e * d⁻¹ := by
  let b := e * d⁻¹
  have he : b • componentRegion a S.left = componentRegion a S.right := by
    rw [hl,hr,mul_smul,inv_smul_smul]
  refine ⟨⟨b,he,?_⟩,rfl⟩
  intro w
  change (b⁻¹ * w.val * b) • componentRegion a S.left = componentRegion a S.left
  have h : w.val • componentRegion a S.right = componentRegion a S.right :=
    S.edgeRight w.property
  rw [mul_smul,mul_smul,he,h,← he,inv_smul_smul]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

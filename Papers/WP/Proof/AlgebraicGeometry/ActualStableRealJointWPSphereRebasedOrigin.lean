import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafQuadraticHol

/-! The initial developing map in the normalised family is a fixed isometry of the reference. -/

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
variable {i : Index (families h₄)}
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

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

theorem MarkedFlow.base_matrix (h : MarkedFlow.Control i flow) :
    ∃ A : SL₂, ∀ z, flow.U x (flow.F.symm z) = A • z := by
  let S := flow.b.toSL2R
  let H := diskMove S 1 flow.F (flow.U x)
  have hh (z : ℂ) (hz : z ∈ 𝔻₀) : AnalyticAt ℂ H z := by
    obtain ⟨B⟩ := flow.rebase h z
    have hu : B.H x = H := by
      have hl : B.lift x = flow.U x := by
        ext w
        rw [Rebase.lift, Homeomorph.trans_apply, flow.vanishes, B.identity]
      rw [Rebase.H, hl]
    have ht : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    rw [← hu]
    exact DifferentiableOn.analyticAt
      (s := {w | DifferentiableAt ℂ (B.H x) w})
      (fun _ hw => DifferentiableAt.differentiableWithinAt hw)
      (ht.eventually ((B.H_regular h hz).mono fun _ hv => hv.2))
  let W := flow.F.symm.trans (flow.U x)
  have he : ⇑W = diskLift (1 : SL₂)⁻¹ ∘ H ∘ diskRead S⁻¹ := by
    funext z
    change _ = diskLift (1 : SL₂)⁻¹ (diskRead 1 (flow.U x
      (flow.F.symm (diskLift S (diskRead S⁻¹ z)))))
    have hd : diskLift S (diskRead S⁻¹ z) = z := by
      simpa only [inv_inv] using diskLift_read S⁻¹ z
    rw [diskLift_read, hd]
    rfl
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ W := by
    rw [he]
    intro z
    have hh₀ : ContDiffAt ℂ ∞ H (diskRead S⁻¹ z) := (hh _ (diskRead_mem _ _)).contDiffAt
    have hm : H (diskRead S⁻¹ z) ∈ 𝔻₀ := mem_ball_zero_iff.mpr (diskMove_mem _ _ _ _ _)
    exact (diskLift_smooth (1 : SL₂)⁻¹ hm).comp z
      (hh₀.contMDiffAt.comp z (diskRead_smooth S⁻¹ z))
  obtain ⟨h₁, h₂⟩ := removable_equivalence W ∅ finite_empty (fun z _ => hs z)
  exact Physical.Disc.half_plane_rigidity W h₁ h₂

theorem MarkedFlow.branch_centre (h : MarkedFlow.Control i flow) :
    ∃ A : SL₂, ∀ {r : Y × ℂ → ℍ} {z : ℂ}, flow.At r z →
      flow.branch r (c₀ x, flow.affineDisk z) = ↑(A • diskLift flow.b.toSL2R z) := by
  obtain ⟨A, ha⟩ := flow.base_matrix h
  refine ⟨A, fun {r z} hr => ?_⟩
  rw [branch, ContinuousLinearEquiv.symm_apply_apply, hr.2.1, ha]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

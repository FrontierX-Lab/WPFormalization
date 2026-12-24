import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCentre

/-! Horizontal lines of the normalized hyperbolic cylinder in the genuine covering disk. -/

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

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)

open scoped Matrix.Norms.Elementwise

def waistLine (T : SL₂) (z : ℍ) (r : ℝ) := diskRead T (Axial.diagonal r • z)

theorem waist_line_smooth (T : SL₂) (z : ℍ) : ContDiff ℝ 1 (waistLine T z) := by
  let F := fun w : ℂ => diskRead T (UpperHalfPlane.ofComplex w)
  let H := fun r : ℝ => (↑(Axial.diagonal r • z) : ℂ)
  have hH : ContDiff ℝ 1 H := by
    simp only [H, Axial.diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).mul contDiff_const
  have he : waistLine T z = F ∘ H := by
    funext r
    rw [Function.comp_apply]
    simp only [waistLine, F, H, UpperHalfPlane.ofComplex_apply]
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro r
  let w := Axial.diagonal r • z
  have hf : ContDiffAt ℂ ∞ F (H r) :=
    ((diskRead_smooth T _).comp (w : ℂ) (UpperHalfPlane.contMDiffAt_ofComplex
      w.im_pos)).contDiffAt
  exact ((hf.restrict_scalars ℝ).of_le (by simp)).comp r hH.contDiffAt

theorem MarkedFlow.waist_matrix (d : Wₙ) (A : SL₂)
    (ha : NormalizesImageAxis (flow.f x).val d A) :
    ∃ T : SL₂,
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      ∀ u : ℍ, diskRead T (Axial.diagonal (physicalLength ((flow.f x).val.hom d)) • u) =
        flow.deck d (diskRead T u) := by
  obtain ⟨B, hB⟩ := flow.base_matrix
  let T := flow.b.toSL2R⁻¹ * (B⁻¹ * A)
  have hh (u : ℍ) :
      flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u := by
    have he : diskRead T u = diskRead flow.b.toSL2R⁻¹ (B⁻¹ • A • u) := by
      simp only [T, diskRead, mul_smul]
    rw [he, hB]
    have hl (w : ℍ) : diskLift flow.b.toSL2R (diskRead flow.b.toSL2R⁻¹ w) = w := by
      simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹ w
    rw [hl, smul_inv_smul]
  refine ⟨T, hh, fun u => ?_⟩
  have hv := diskRead_mem T (Axial.diagonal (physicalLength ((flow.f x).val.hom d)) • u)
  rw [← diskRead_lift flow.b.toSL2R hv, ← diskRead_lift flow.b.toSL2R (flow.deck_mem d _)]
  apply congrArg (diskRead flow.b.toSL2R⁻¹)
  apply flow.F.symm.injective
  apply (flow.U x).injective
  rw [hh, flow.reference_deck, flow.equiv.self_of_nhds, hh]
  conv_rhs => rw [ha.2]
  change _ = (A * Axial.diagonal _ * A⁻¹) • (A • u)
  rw [mul_smul, inv_smul_smul, mul_smul]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

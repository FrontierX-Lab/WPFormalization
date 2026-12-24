import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowZSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPotential
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanVelocity

/-! The length differential is a period of the genuine affine current on the covering disk. -/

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

theorem MarkedFlow.length_jump (hc : MarkedFlow.Control h i flow)
    (v : V) (d : Wₙ) (A : SL₂) (ha : NormalizesImageAxis (flow.f x).val d A)
    (z : ℂ) (hz : z ∈ 𝔻₀) :
    trace (generator A) (flow.Z hc v (flow.deck d z)) -
        trace (generator A) (flow.Z hc v z) =
      fderiv ℝ (fun y => physicalLength ((flow.f y).val.hom d)) x v := by
  have hf : act ((flow.f x).val.hom d) (generator A) = generator A := by
    rw [ha.2, generator_fix]
  have he := trace_act ((flow.f x).val.hom d) (generator A) (flow.Z hc v z)
  rw [hf] at he
  rw [flow.Z_deck hc v d hz, trace_add, he, add_sub_cancel_right, trace_comm,
    velocity_length flow.regular v d A ha]

theorem MarkedFlow.length_period (hc : MarkedFlow.Control h i flow)
    (v : V) (d : Wₙ) (A : SL₂) (ha : NormalizesImageAxis (flow.f x).val d A)
    {γ : ℝ → ℂ} (hg : ContDiff ℝ 1 γ) (hd : ∀ t, γ t ∈ 𝔻₀)
    {a b : ℝ} (he : γ b = flow.deck d (γ a)) :
    (∫ t in a..b, trace (generator A) (fderiv ℝ (flow.Z hc v) (γ t) (deriv γ t))) =
      fderiv ℝ (fun y => physicalLength ((flow.f y).val.hom d)) x v := by
  let L := dot (generator A)
  let f := L ∘ flow.Z hc v ∘ γ
  have hz (t) := (flow.Z_smooth hc v).contDiffAt (isOpen_ball.mem_nhds (hd t))
  have hf : ContDiff ℝ 1 f :=
    L.contDiff.comp (contDiff_iff_contDiffAt.mpr
      (fun t => ((hz t).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp t hg.contDiffAt))
  have hu (t) : deriv f t =
      trace (generator A) (fderiv ℝ (flow.Z hc v) (γ t) (deriv γ t)) := by
    have hγ := (hg.differentiable one_ne_zero t).hasDerivAt
    have hZ := ((hz t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
    exact (L.hasFDerivAt.comp_hasDerivAt t hZ).deriv
  simp_rw [← hu]
  obtain ⟨h₁, h₂⟩ := contDiff_one_iff_deriv.mp hf
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => h₁ t)
    (h₂.intervalIntegrable _ _)]
  change trace (generator A) (flow.Z hc v (γ b)) - trace (generator A) (flow.Z hc v (γ a)) = _
  rw [he, flow.length_jump hc v d A ha (γ a) (hd a)]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistAverage

/-! Every parallel ray gives the same complex quadratic period. -/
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

variable {g n : ℕ} {hr : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)


open Drop Drop.Genus Pieces.Moving Pieces.Moving.FibreIntegral Relative
open scoped Matrix.Norms.Elementwise

local notation "Jₙ" => Hermitian.J (WP.dimension g n)
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g n) v
variable (S : System (Drop.forget hr) ((domains hr).curve i (complexify (WP.dimension g n) x)))
  (k : Fin S.size)
local notation "φ" => leafLog (markedMetric hr) (And.left (MarkedFlow.valid flow)) S k
local notation "R" => diskChart hr (Y₀ x) (S.disk k)

open Physical.Holonomy.Goldman.Periods.Reflection

local notation "t" => MarkedFlow.waistCoord flow S k
variable {A T : SL(2, ℝ)} {w : ℂ}
local notation "a₀" => c₀ x

local notation "i₀" => UpperHalfPlane.I

variable {L : ℝ} {d : Deck (Subtype.val (actualWPReference g n hr))}

def MarkedFlow.waistLineQ (T : SL₂) (v : V) (u r : ℝ) :=
  flow.waistQuadratic T v (waistPlane (u, r)) * waistPlane (u, r) ^ 2

theorem MarkedFlow.waist_line_shift (T : SL₂) (v : V) (u r : ℝ) :
    flow.waistLineQ T v u r = flow.waistLogQ T v (waistShift u + r) := by
  rw [waistLineQ,waistLogQ,waist_exp_shift]

theorem MarkedFlow.waist_line_zero (T : SL₂) (v : V) (r : ℝ) :
    flow.waistLineQ T v 0 r = flow.waistLogQ T v r := by
  simp [flow.waist_line_shift,waistShift]

theorem MarkedFlow.waist_line_continuous (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (u : ℝ) : Continuous (flow.waistLineQ T v u) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hp : ContinuousAt (fun s : ℝ => waistPlane (u, s)) r :=
    waist_plane_continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hz : 0 < (waistPlane (u, r)).im := (waistLift _).im_pos
  exact ((flow.waist_quadratic_analytic hc ht v hz).continuousAt.comp
    (f := fun s => waistPlane (u, s)) hp).mul (hp.pow 2)

theorem MarkedFlow.waist_line_period (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u))
    (hL : 0 < L) (hS : L < 1 / 4) (v : V) {u : ℝ} (hu : u ∈ Icc (-(1 / 16) : ℝ) (1 / 16)) :
    (∫ r in (0 : ℝ)..L, flow.waistLineQ T v u r) =
      ∫ r in (0 : ℝ)..L, flow.waistLogQ T v r := by
  have hf : DifferentiableOn ℂ (flow.waistLogQ T v) (ball 0 1) :=
    fun _ hz => (flow.waist_log_analytic hc ht v
      (waist_exp_ball hz)).differentiableAt.differentiableWithinAt
  simp_rw [flow.waist_line_shift]
  exact waist_period_translate hL hS hf (fun _ hz =>
    flow.waist_log_periodic hc ht hd v (waist_exp_ball
      (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz))) (waist_shift_small hu)

theorem MarkedFlow.waist_line_read (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u))
    (hL : 0 < L) (hS : L < 1 / 4) (v : V) {u : ℝ} (hu : u ∈ Icc (-(1 / 16) : ℝ) (1 / 16)) :
    (∫ r in (0 : ℝ)..L, 2 * (flow.waistLineQ T v u r).re) =
      ∫ r in (0 : ℝ)..L, 2 * (flow.waistLogQ T v r).re := by
  have hi : IntervalIntegrable (flow.waistLineQ T v u) volume 0 L :=
    (flow.waist_line_continuous hc ht v u).intervalIntegrable (0 : ℝ) L
  have hj : IntervalIntegrable (flow.waistLineQ T v 0) volume 0 L :=
    (flow.waist_line_continuous hc ht v 0).intervalIntegrable (0 : ℝ) L
  have h₁ := Complex.reCLM.intervalIntegral_comp_comm hi
  have h₂ := Complex.reCLM.intervalIntegral_comp_comm hj
  simp_rw [flow.waist_line_zero] at h₂
  rw [flow.waist_line_period hc ht hd hL hS v hu] at h₁
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact congrArg (2 * ·) (h₁.trans h₂.symm)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

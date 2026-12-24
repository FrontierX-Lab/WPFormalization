import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistReading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistOff

/-! A single holomorphic differential on the normalized waist plane. -/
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

theorem MarkedFlow.waist_member (T : SL₂) {z : ℂ} (hz : 0 < z.im) :
    ∃ j : Fin S.size, z ∈ flow.waistOpen S j T := by
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ j, flow.waistShare S j T z) ≠ 0 by rw [flow.waist_share_sum]; norm_num)
  refine ⟨j,flow.waist_coord_active S j hz ?_⟩
  intro h
  exact hj (by rw [waistShare,h,zero_div])

def MarkedFlow.waistQuadratic (T : SL₂) (v : V) (z : ℂ) := by
  classical
  exact if h : 0 < z.im then
    flow.waistLocalQ flow.S (flow.waist_member flow.S T h).choose T v z else 0

theorem waist_scalar_ext {a b u : ℂ} (hu : u ≠ 0)
    (he : ∀ c, 2 * (a * u ^ 2 * c).re = 2 * (b * u ^ 2 * c).re) : a = b := by
  have hh := he 1
  have hi := he Complex.I
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  apply Complex.ext
  · simpa using hh
  rw [Complex.mul_I_re,Complex.mul_I_re] at hi
  linarith

theorem MarkedFlow.waist_quadratic_chart (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hw : w ∈ flow.waistOpen S k T) (v : V) :
    flow.waistQuadratic T v w = flow.waistLocalQ S k T v w := by
  let j := (flow.waist_member flow.S T hw.1).choose
  let B := mirrorSL (halfFrame w 0)
  have hb : axisMap B Complex.I = w := by
    rw [axis_map_I]
    exact congrArg UpperHalfPlane.coe (waist_frame_point ⟨w,hw.1⟩ 0)
  have hm : w ∈ flow.waistOpen flow.S j T := (flow.waist_member flow.S T hw.1).choose_spec
  rw [waistQuadratic,dite_eq_left hw.1]
  apply waist_scalar_ext (show axisInput B ≠ 0 from
    mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (axis_denom_ne B))) Complex.I_ne_zero)
  intro c
  have h₁ := flow.waist_local_read flow.S j hc ht B (hb.symm ▸ hm) v c
  have h₂ := flow.waist_local_read S k hc ht B (hb.symm ▸ hw) v c
  dsimp only at h₁ h₂
  rw [hb] at h₁ h₂
  exact h₁.symm.trans h₂

theorem MarkedFlow.waist_quadratic_analytic (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (hw : 0 < w.im) : AnalyticAt ℂ (flow.waistQuadratic T v) w := by
  obtain ⟨j,hj⟩ := flow.waist_member flow.S T hw
  apply DifferentiableOn.analyticAt _ ((flow.waist_open flow.S j T).mem_nhds hj)
  intro y hy
  have hE := flow.waist_coord_analytic flow.S j hy
  have ho := flow.waist_coord_point flow.S j hy
  have hq := fibre_quadratic_off flow.valid.1 flow.S j (c₀ v) hy.2.2
    (fun u => ho.symm ▸ flow.waist_unmarked _ u)
  have he : flow.waistQuadratic T v =ᶠ[𝓝 y] flow.waistLocalQ flow.S j T v :=
    ((flow.waist_open flow.S j T).eventually_mem hy).mono fun _ hu =>
      flow.waist_quadratic_chart flow.S j hc ht hu v
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  exact (hq.comp y hE.differentiableAt).mul (hE.deriv.differentiableAt.pow 2)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistQuadratic

/-! The physical waist speed is twice the real part of the lifted differential. -/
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

def waistExp (u : ℂ) := Complex.exp u * Complex.I

def MarkedFlow.waistLogQ (T : SL₂) (v : V) (u : ℂ) :=
  flow.waistQuadratic T v (waistExp u) * waistExp u ^ 2

theorem waist_exp_real (r : ℝ) : waistExp r = waistPoint i₀ r := by
  rw [waistExp,waistPoint,Axial.diagonal_smul,UpperHalfPlane.coe_pos_real_smul,
    Complex.real_smul,Complex.ofReal_exp]
  rfl

theorem axis_input_diag (r : ℝ) : axisInput (Axial.diagonal r) = waistPoint i₀ r := by
  rw [← waist_exp_real,axisInput,axisDenom,WP.Geometry.HyperbolicCollar.diagonal_val]
  simp only [Matrix.of_apply,Matrix.cons_val_one,Matrix.cons_val_zero,Complex.ofReal_zero,
    zero_mul,zero_add,Complex.ofReal_inv,inv_pow,inv_inv]
  rw [← Complex.ofReal_pow,sq,← Real.exp_add,add_halves,waistExp,Complex.ofReal_exp]

theorem MarkedFlow.waist_speed_quadratic (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (r : ℝ) :
    flow.waistSpeed hc A T v i₀ r = 2 * (flow.waistLogQ T v r).re := by
  have he : axisMap (Axial.diagonal r) Complex.I = waistPoint i₀ r := axis_map_I _
  have hy : 0 < (waistPoint i₀ r).im := (Axial.diagonal r • i₀).im_pos
  obtain ⟨k,hk⟩ := flow.waist_member flow.S T hy
  have hu := flow.waist_local_read flow.S k hc ht (Axial.diagonal r) (he.symm ▸ hk) v 1
  dsimp only at hu
  have ha : generator (A * Axial.diagonal r) = generator A := by
    rw [generator,map_mul,act_mul,unit_fix,generator]
  have hw : waistChart T (waistPoint i₀ r) = waistLine T i₀ r := waist_chart_at T _
  have hs := (flow.Z_smooth hc v).contDiffAt (isOpen_ball.mem_nhds
    (show waistChart T (waistPoint i₀ r) ∈ 𝔻₀ from hw.symm ▸ diskRead_mem _ _))
  rw [he,axis_input_diag,mul_one,mul_one,ha,← flow.waist_quadratic_chart flow.S k hc ht hk,
    fderiv_comp _ (hs.differentiableAt (by simp))
      ((waist_chart_analytic T _).differentiableAt.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,hw,← waist_line_deriv] at hu
  rw [waistLogQ,waist_exp_real]
  exact hu

theorem MarkedFlow.waist_log_analytic (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (hw : 0 < (waistExp w).im) : AnalyticAt ℂ (flow.waistLogQ T v) w := by
  have he : AnalyticAt ℂ waistExp w :=
    (show AnalyticAt ℂ Complex.exp w from
    analyticAt_id.cexp).mul analyticAt_const
  exact ((flow.waist_quadratic_analytic hc ht v hw).comp he).mul (he.pow _)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

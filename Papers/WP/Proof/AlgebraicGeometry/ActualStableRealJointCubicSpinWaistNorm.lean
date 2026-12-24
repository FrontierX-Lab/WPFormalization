import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistNative

/-! The exact energy density and integrated bound of the normalized differential. -/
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

theorem MarkedFlow.waist_trace_local (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (hw : w ∈ flow.waistOpen S k T) :
    flow.waistTrace hc T v w = 8 * ‖flow.waistQuadratic T v w‖ ^ 2 * w.im ^ 2 := by
  have hd := flow.waist_exp_metric S k hc ht hw
  obtain ⟨G,hg,hφ,_,hZ⟩ := flow.waist_reads S k hc ht hw
  have hE := flow.waist_coord_analytic S k hw
  have hJ : c₀ (Jv v) = Jₙ (c₀ v) := complex_rotation v
  have hμ : Physical.Liouville.tangent Jₙ φ (c₀ v) (a₀, t T w) =
      Physical.Liouville.tangent Jₙ (poincareLog G) (c₀ v) (a₀, t T w) :=
    (mu_germ (hφ.fun_comp Complex.ofReal)
      (ver (Model (WP.dimension g n)) 1, ver (Model (WP.dimension g n)) Complex.I)
      (basePair Jₙ (c₀ v))).self_of_nhds
  obtain ⟨_, hh⟩ := marked_current Jₙ hg
  have hj : |(fderiv ℝ (t T) w).det| = Complex.normSq (deriv (t T) w) := by
    rw [hE.differentiableAt.fderiv_restrictScalars ℝ,Plane.determinant]
    rfl
  rw [waistTrace,(hZ v).fderiv_eq,(hZ (Jv v)).fderiv_eq,hJ,
    trace_affine_comp hE ((hh (c₀ v)).2.1.differentiableAt (by simp))
      ((hh (Jₙ (c₀ v))).2.1.differentiableAt (by simp)),marked_wedge Jₙ hg,
    Drop.Several.regular_diagonal hg,hj,← hμ,← hφ.self_of_nhds,
    flow.waist_quadratic_chart S k hc ht hw,waistLocalQ,norm_mul,norm_pow,
    fibre_quadratic_norm,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  linear_combination -4 * Real.exp (φ (a₀, t T w)) * ‖deriv (t T) w‖ ^ 2 *
    ‖Physical.Liouville.tangent Jₙ φ (c₀ v) (a₀, t T w)‖ ^ 2 * hd

theorem MarkedFlow.waist_trace_quadratic (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (hw : 0 < w.im) :
    flow.waistTrace hc T v w = 8 * ‖flow.waistQuadratic T v w‖ ^ 2 * w.im ^ 2 := by
  obtain ⟨j,hj⟩ := flow.waist_member flow.S T hw
  exact flow.waist_trace_local flow.S j hc ht v hj

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

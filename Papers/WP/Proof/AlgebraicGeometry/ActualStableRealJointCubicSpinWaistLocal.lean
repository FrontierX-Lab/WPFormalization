import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistFrame

/-! Axial current estimates in the normalized developing plane. -/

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


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface hr (Y₀ x)
local notation "a₀" => c₀ x

open Surface.Sphere
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)
open Drop Drop.Several
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g n) v

def waistChart (T : SL₂) (w : ℂ) := diskRead T (UpperHalfPlane.ofComplex w)

theorem waist_chart_at (T : SL₂) (z : ℍ) : waistChart T z = diskRead T z := by
  rw [waistChart,UpperHalfPlane.ofComplex_apply]

theorem waist_chart_analytic (T : SL₂) (z : ℍ) : AnalyticAt ℂ (waistChart T) (z : ℂ) :=
  ((diskRead_analytic T _).comp (z : ℂ)
    (UpperHalfPlane.contMDiffAt_ofComplex z.im_pos)).contDiffAt.analyticAt

def waistPoint (z : ℍ) (r : ℝ) : ℂ := ↑(Axial.diagonal r • z)

theorem waist_point_deriv (z : ℍ) (r : ℝ) : HasDerivAt (waistPoint z) (waistPoint z r) r := by
  unfold waistPoint
  simp only [Axial.diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (Real.hasDerivAt_exp r)).mul_const (z : ℂ)

theorem waist_line_deriv (T : SL₂) (z : ℍ) (r : ℝ) :
    deriv (waistLine T z) r = fderiv ℝ (waistChart T) (waistPoint z r) (waistPoint z r) := by
  have he : waistLine T z = waistChart T ∘ waistPoint z :=
    funext fun s => (waist_chart_at T _).symm
  rw [he]
  exact (((waist_chart_analytic T _).differentiableAt.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    r (waist_point_deriv z r)).deriv

def MarkedFlow.waistTrace (h : MarkedFlow.Control hr i flow)
    (T : SL₂) (v : V) (w : ℂ) :=
  traceWedge (fderiv ℝ (flow.Z h v ∘ waistChart T) w)
    (fderiv ℝ (flow.Z h (Jv v) ∘ waistChart T) w)

def MarkedFlow.waistSpeed (h : MarkedFlow.Control hr i flow)
    (A T : SL₂) (v : V) (z : ℍ) (r : ℝ) :=
  trace (generator A) (fderiv ℝ (flow.Z h v) (waistLine T z r) (deriv (waistLine T z) r))

theorem MarkedFlow.waist_chart_trace (h : MarkedFlow.Control hr i flow) (A T : SL₂)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (z : ℍ) (hi : z.im = 1) (hu : |z.re| ≤ 1) (r : ℝ) (w : ℂ) :
    ‖trace (generator A) (fderiv ℝ (flow.Z h v ∘ waistChart T) (waistPoint z r) w)‖ ^ 2 ≤
      1024 * (flow.waistTrace h T v (waistPoint z r) * ‖w‖ ^ 2) := by
  let p := waistPoint z r
  have hk : AnalyticAt ℂ (waistChart T) (waistPoint z r) :=
    waist_chart_analytic T (Axial.diagonal r • z)
  have hz : waistChart T p ∈ 𝔻₀ := by
    rw [show p = ↑(Axial.diagonal r • z) from rfl,waist_chart_at]
    exact diskRead_mem _ _
  obtain ⟨t,_,_,b,ha,hb,he⟩ := flow.disk_parameter h hk hz
  let g := flow.branch b
  have hg : ∀ᶠ q in 𝓝 (c₀ x, t (waistPoint z r)), RegularMap g q := hb.2
  have hj : c₀ (Jv v) = Jₙ (c₀ v) := complex_rotation v
  obtain ⟨θ, hθ⟩ := marked_frame_derivative Jₙ hg (c₀ v)
  obtain ⟨_, hs⟩ := marked_current Jₙ hg
  have hy : g (c₀ x, t (waistPoint z r)) = (↑(A • Axial.diagonal r • z) : ℂ) := by
    rw [show g = flow.branch b from rfl, MarkedFlow.branch, MarkedFlow.transit,
      ContinuousLinearEquiv.symm_apply_apply, hb.1.1, waistPoint, waist_chart_at,ht]
  rw [MarkedFlow.waistTrace,(he v).fderiv_eq,(he (Jv v)).fderiv_eq,hj]
  conv_lhs =>
    rw [fderiv_comp _ ((hs (c₀ v)).2.1.differentiableAt (by simp))
      (ha.differentiableAt.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hθ, hy]
  have h₀ := waist_trace_frame A z hi hu r θ
    (deformation Jₙ (poincareLog g) (c₀ v) (c₀ x, t (waistPoint z r))
      (fderiv ℝ t (waistPoint z r) w))
  refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans ?_
  rw [mul_pow, show (32 : ℝ)^2 = 1024 by norm_num]
  exact mul_le_mul_of_nonneg_left (regular_size ha hg _ _) (by norm_num)

theorem MarkedFlow.waist_speed_bound (h : MarkedFlow.Control hr i flow) (A T : SL₂)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (z : ℍ) (hi : z.im = 1) (hu : |z.re| ≤ 1) (r : ℝ) :
    flow.waistSpeed h A T v z r ^ 2 ≤
      1024 * (flow.waistTrace h T v (waistPoint z r) * ‖waistPoint z r‖ ^ 2) := by
  have hh := flow.waist_chart_trace h A T ht v z hi hu r (waistPoint z r)
  have he : waistChart T (waistPoint z r) = waistLine T z r := waist_chart_at T _
  have hs := (flow.Z_smooth h v).contDiffAt (isOpen_ball.mem_nhds
    (show waistChart T (waistPoint z r) ∈ 𝔻₀ from he.symm ▸ diskRead_mem _ _))
  rw [fderiv_comp _ (hs.differentiableAt (by simp))
    ((waist_chart_analytic T _).differentiableAt.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply, he,← waist_line_deriv,Real.norm_eq_abs,sq_abs] at hh
  exact hh

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

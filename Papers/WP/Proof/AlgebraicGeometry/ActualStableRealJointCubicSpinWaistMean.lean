import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistLocal

/-! The square-integrable axial period and its uniformly normalized energy bound. -/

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


open scoped Matrix.Norms.Elementwise
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g n) v

theorem waist_cauchy {L : ℝ} (hL : 0 ≤ L) (F : ℝ → ℝ) (hF : Continuous F) :
    (-L * ∫ r in (0 : ℝ)..L, F r) ^ 2 ≤ L ^ 3 * ∫ r in (0 : ℝ)..L, F r ^ 2 := by
  let m := ∫ r in (0 : ℝ)..L, F r
  have h : 0 ≤ ∫ r in (0 : ℝ)..L, L ^ 2 * (F r ^ 2) - 2 * L * m * F r + m ^ 2 := by
    apply intervalIntegral.integral_nonneg hL
    intro r _
    nlinarith only [sq_nonneg (L * F r - m)]
  have h₁ : Continuous (fun r => L ^ 2 * (F r ^ 2)) := by fun_prop
  have h₂ : Continuous (fun r => 2 * L * m * F r) := by fun_prop
  have h₃ : Continuous (fun r => L ^ 2 * (F r ^ 2) - 2 * L * m * F r) := h₁.sub h₂
  rw [intervalIntegral.integral_add (h₃.intervalIntegrable _ _)
    (intervalIntegrable_const), intervalIntegral.integral_sub
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  dsimp only [m] at h
  nlinarith only [mul_nonneg hL h]

theorem MarkedFlow.waist_speed_continuous (h : MarkedFlow.Control hr i flow)
    (A T : SL₂) (v : V) (z : ℍ) : Continuous (flow.waistSpeed h A T v z) := by
  have hd := waist_line_smooth T z
  apply continuous_iff_continuousAt.mpr
  intro r
  have hz := (flow.Z_smooth h v).contDiffAt (isOpen_ball.mem_nhds
    (show waistLine T z r ∈ 𝔻₀ from diskRead_mem _ _))
  have hm := (hz.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).continuousAt.comp hd.continuous.continuousAt
  exact (dot (generator A)).continuous.continuousAt.comp
    (hm.clm_apply (contDiff_one_iff_deriv.mp hd).2.continuousAt)

theorem MarkedFlow.waist_trace_continuous (h : MarkedFlow.Control hr i flow)
    (T : SL₂) (v : V) (z : ℍ) : ContinuousAt (flow.waistTrace h T v) (z : ℂ) := by
  have hz : waistChart T z ∈ 𝔻₀ := by rw [waist_chart_at]; exact diskRead_mem _ _
  have hc (u : V) (w : ℂ) :
      ContinuousAt (fun p => fderiv ℝ (flow.Z h u ∘ waistChart T) p w) (z : ℂ) := by
    have hh := (flow.Z_smooth h u).contDiffAt (isOpen_ball.mem_nhds hz)
    have hb : ContDiffAt ℝ ∞ (waistChart T) (z : ℂ) :=
      ((waist_chart_analytic T z).contDiffAt).restrict_scalars ℝ
    exact ((hh.comp _ hb).fderiv_right (show ∞ + 1 ≤ ∞ by simp)).continuousAt.clm_apply
      continuousAt_const
  exact ((dot.continuous.continuousAt.comp (hc v 1)).clm_apply (hc (Jv v) Complex.I)).sub
    ((dot.continuous.continuousAt.comp (hc v Complex.I)).clm_apply (hc (Jv v) 1))

def MarkedFlow.waistDensity (h : MarkedFlow.Control hr i flow)
    (T : SL₂) (v : V) (z : ℍ) (r : ℝ) :=
  Real.exp r ^ 2 * flow.waistTrace h T v (waistPoint z r)

theorem MarkedFlow.waist_density_continuous (h : MarkedFlow.Control hr i flow)
    (T : SL₂) (v : V) (z : ℍ) : Continuous (flow.waistDensity h T v z) := by
  refine continuous_iff_continuousAt.mpr fun r =>
    (Real.continuous_exp.continuousAt.pow 2).mul ?_
  have hw : ContinuousAt (flow.waistTrace h T v) (waistPoint z r) :=
    flow.waist_trace_continuous h T v (Axial.diagonal r • z)
  exact hw.comp (waist_point_deriv z r).continuousAt

theorem MarkedFlow.waist_density_bound (h : MarkedFlow.Control hr i flow) (A T : SL₂)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (z : ℍ) (hi : z.im = 1) (hu : |z.re| ≤ 1) (r : ℝ) :
    flow.waistSpeed h A T v z r ^ 2 ≤ 2048 * flow.waistDensity h T v z r := by
  have hp := flow.waist_chart_trace h A T ht v z hi hu r 1
  rw [norm_one,one_pow,mul_one] at hp
  have h₀ : 0 ≤ flow.waistTrace h T v (waistPoint z r) := by
    linarith only [hp,sq_nonneg ‖trace (generator A)
      (fderiv ℝ (flow.Z h v ∘ waistChart T) (waistPoint z r) 1)‖]
  have hz : ‖waistPoint z r‖ ^ 2 ≤ Real.exp r ^ 2 * 2 := by
    simp only [waistPoint,Axial.diagonal_smul,UpperHalfPlane.coe_pos_real_smul,Complex.real_smul,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,UpperHalfPlane.coe_im,hi,
      UpperHalfPlane.coe_re]
    nlinarith [abs_le.mp hu]
  refine (flow.waist_speed_bound h A T ht v z hi hu r).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz h₀)
    (by norm_num : (0 : ℝ) ≤ 1024)).trans_eq (by rw [waistDensity]; ring)

theorem MarkedFlow.waist_mean_bound (h : MarkedFlow.Control hr i flow) (A T : SL₂)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (z : ℍ) (hi : z.im = 1) (hu : |z.re| ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    (-L * ∫ r in (0 : ℝ)..L, flow.waistSpeed h A T v z r) ^ 2 ≤
      2048 * L ^ 3 * ∫ r in (0 : ℝ)..L, flow.waistDensity h T v z r := by
  have hs := flow.waist_speed_continuous h A T v z
  have hw := flow.waist_density_continuous h T v z
  refine (waist_cauchy hL _ hs).trans ?_
  rw [mul_comm (2048 : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hL ((hs.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul hw).intervalIntegrable _ _) fun r _ =>
      flow.waist_density_bound h A T ht v z hi hu r

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistFibre

/-! Integrating the uniform period estimate over a strip of fixed transverse width. -/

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


def waistPlane (p : ℝ × ℝ) := (waistLift p : ℂ)

theorem waist_plane_eq (p : ℝ × ℝ) :
    waistPlane p = Real.exp p.2 * ((p.1 : ℂ) + Complex.I) := by
  simp only [waistPlane,waistLift,Axial.diagonal_smul,UpperHalfPlane.coe_pos_real_smul,
    Complex.real_smul,waistSeed,UpperHalfPlane.coe_vadd,UpperHalfPlane.coe_I]

theorem waist_plane_continuous : Continuous waistPlane := by
  simp_rw [show waistPlane = fun p => Real.exp p.2 * ((p.1 : ℂ) + Complex.I) from
    funext waist_plane_eq]
  fun_prop

def MarkedFlow.waistArea (hc : MarkedFlow.Control hr i flow) (T : SL₂) (v : V) (p : ℝ × ℝ) :=
  Real.exp p.2 ^ 2 * flow.waistTrace hc T v (waistPlane p)

theorem MarkedFlow.waist_area_continuous (hc : MarkedFlow.Control hr i flow) (T : SL₂) (v : V) :
    Continuous (flow.waistArea hc T v) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hw : ContinuousAt (flow.waistTrace hc T v) (waistPlane p) :=
    flow.waist_trace_continuous hc T v (waistLift p)
  exact ((Real.continuous_exp.comp continuous_snd).continuousAt.pow 2).mul
    (hw.comp waist_plane_continuous.continuousAt)

theorem MarkedFlow.waist_area_integrable (hc : MarkedFlow.Control hr i flow) (T : SL₂)
    (v : V) (L : ℝ) : IntegrableOn (flow.waistArea hc T v) (waistRectangle L) := by
  have hk : IsCompact (Icc (-(1/16) : ℝ) (1/16) ×ˢ Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  refine ((flow.waist_area_continuous hc T v).continuousOn.integrableOn_compact
    hk).mono_set ?_
  exact Set.prod_mono (Subset.refl _) Ico_subset_Icc_self

theorem MarkedFlow.waist_area_bound (hc : MarkedFlow.Control hr i flow) (T : SL₂)
    (v : V) {L B : ℝ} (hL : 0 < L)
    (h : ∀ z : ℍ, z.im = 1 → |z.re| ≤ 1 →
      B ≤ 2048 * L ^ 3 * ∫ r in (0 : ℝ)..L, flow.waistDensity hc T v z r) :
    B ≤ 16384 * L ^ 3 * ∫ p in waistRectangle L, flow.waistArea hc T v p := by
  let s := Set.Icc (-(1/16) : ℝ) (1/16)
  let t := Set.Ico (0 : ℝ) L
  let F := flow.waistArea hc T v
  have hi : IntegrableOn F (s ×ˢ t) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact flow.waist_area_integrable hc T v L
  have hj : IntegrableOn (fun u => ∫ r in t, F (u,r)) s := by
    rw [IntegrableOn,← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  have hm : (∫ _ in s, B) ≤ ∫ u in s, 2048 * L ^ 3 * ∫ r in t, F (u,r) := by
    apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (hj.const_mul _) measurableSet_Icc
    intro u hu
    have hz : |(waistSeed u).re| ≤ 1 := by
      rw [waist_seed_re]
      exact (abs_le.mpr hu).trans (by norm_num)
    have hh := h _ (waist_seed_im u) hz
    rw [intervalIntegral.integral_of_le hL.le,← integral_Ico_eq_integral_Ioc] at hh
    exact hh
  rw [setIntegral_const, show volume.real s = 1/8 by
    rw [Real.volume_real_Icc_of_le (by norm_num : -(1/16 : ℝ) ≤ 1/16)]
    norm_num, smul_eq_mul, integral_const_mul,← setIntegral_prod F hi] at hm
  rw [Measure.volume_eq_prod]
  change B ≤ 16384 * L ^ 3 * ∫ p in s ×ˢ t, F p ∂(volume.prod volume)
  linarith only [hm]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

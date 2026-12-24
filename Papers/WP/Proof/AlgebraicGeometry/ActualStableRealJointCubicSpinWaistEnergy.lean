import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistNorm

/-! The squared logarithmic differential is controlled on one embedded period. -/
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

def MarkedFlow.waistEnergy (T : SL₂) (v : V) (p : ℝ × ℝ) :=
  ‖flow.waistQuadratic T v (waistPlane p) * waistPlane p ^ 2‖ ^ 2

theorem waist_plane_im (p : ℝ × ℝ) : (waistPlane p).im = Real.exp p.2 := by
  rw [waist_plane_eq,Complex.mul_im]
  simp [-Complex.ofReal_exp]

theorem waist_plane_norm (p : ℝ × ℝ) :
    ‖waistPlane p‖ ^ 2 = Real.exp p.2 ^ 2 * (p.1 ^ 2 + 1) := by
  rw [waist_plane_eq,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,sq]

theorem MarkedFlow.waist_energy_area (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (p : ℝ × ℝ) :
    8 * flow.waistEnergy T v p = (p.1 ^ 2 + 1) ^ 2 * flow.waistArea hc T v p := by
  have hh : 0 < (waistPlane p).im := (waistLift p).im_pos
  rw [waistEnergy,norm_mul,norm_pow,waist_plane_norm,waistArea,
    flow.waist_trace_quadratic hc ht v hh,waist_plane_im]
  ring

theorem MarkedFlow.waist_energy_integrable (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) (L : ℝ) : IntegrableOn (flow.waistEnergy T v) (waistRectangle L) := by
  have hh : Continuous (flow.waistEnergy T v) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hz : 0 < (waistPlane p).im := (waistLift p).im_pos
    have he := (flow.waist_quadratic_analytic hc ht v hz).continuousAt.comp
      (waist_plane_continuous.continuousAt (x := p))
    exact (he.mul (waist_plane_continuous.continuousAt.pow 2)).norm.pow 2
  have hk : IsCompact (Icc (-(1/16) : ℝ) (1/16) ×ˢ Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hh.continuousOn.integrableOn_compact hk).mono_set
    (Set.prod_mono (Subset.refl _) Ico_subset_Icc_self)

theorem MarkedFlow.waist_energy_le_native (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    {L : ℝ} (hi : InjOn (flow.waistFibre T) (waistRectangle L)) (v : V) :
    (∫ p in waistRectangle L, flow.waistEnergy T v p) ≤
      nativeTrace flow.valid.1 S (c₀ v) (Jₙ (c₀ v)) := by
  refine le_trans ?_ (flow.waist_area_le_native S hc v hi)
  refine setIntegral_mono_on (flow.waist_energy_integrable hc ht v L)
    (flow.waist_area_integrable hc T v L) (measurableSet_Icc.prod measurableSet_Ico) ?_
  intro p hp
  have hr : p.1 ^ 2 ≤ 1 := by
    have hh := hp.1
    nlinarith [hh.1,hh.2]
  have h₀ : 0 ≤ flow.waistArea hc T v p := by
    rw [waistArea,flow.waist_trace_quadratic hc ht v (show
      0 < (waistPlane p).im from (waistLift p).im_pos)]
    positivity
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 8 from by norm_num)
  rw [flow.waist_energy_area hc ht]
  refine mul_le_mul_of_nonneg_right ?_ h₀
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg p.1)]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

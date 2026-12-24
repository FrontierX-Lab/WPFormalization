import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistCover

/-! Pulling the weighted native trace back to the normalized plane. -/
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

def MarkedFlow.waistPiece (v : V) (z : ℂ) :=
  S.weight k k z * traceWedge
    (deformation Jₙ φ (c₀ v) (c₀ x,z)) (deformation Jₙ φ (Jₙ (c₀ v)) (c₀ x,z))

def MarkedFlow.waistShare (T : SL₂) (w : ℂ) :=
  let p := (flow.projection (waistChart T w)).point
  (S.disk k).cutoff p / S.total p

theorem MarkedFlow.waist_share_sum (T : SL₂) (w : ℂ) :
    ∑ k, flow.waistShare S k T w = 1 := by
  simp only [MarkedFlow.waistShare,← Finset.sum_div]
  exact div_self (S.total_pos (flow.projection (waistChart T w)).ground).ne'

theorem MarkedFlow.waist_piece_integrable (v : V) : Integrable (flow.waistPiece S k v) :=
  fibre_integrable_trace flow.valid.1 S k (c₀ v) (Jₙ (c₀ v))

theorem MarkedFlow.waist_piece_nonneg (v : V) : 0 ≤ᵐ[volume] flow.waistPiece S k v := by
  filter_upwards [Physical.Liouville.Puncture.no_origin] with w hn
  rw [Pi.zero_apply,MarkedFlow.waistPiece]
  by_cases h : S.weight k k w = 0
  · simp [h]
  have hz := S.weight_inner k (subset_tsupport _ h)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ho := fun t (ht : (S.disk k).point w = (Y₀ x).prestable.marks t) =>
    hn ((S.patch k).isolated w hd t ht)
  have hw : 0 ≤ S.weight k k w := by
    rw [System.weight,System.total]
    exact mul_nonneg (S.disk k).pad.nonneg (div_nonneg
      ((S.disk k).cutoff_nonneg _) (Finset.sum_nonneg fun a _ => (S.disk a).cutoff_nonneg _))
  apply mul_nonneg hw
  rw [fibre_diagonal flow.valid.1 S k hz ho]
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

variable {T : SL(2, ℝ)} {w : ℂ}

theorem MarkedFlow.waist_transfer (hc : MarkedFlow.Control hr i flow)
    (v : V) (hw : w ∈ flow.waistOpen S k T) :
    flow.waistShare S k T w * flow.waistTrace hc T v w =
      |(fderiv ℝ (flow.waistCoord S k T) w).det| •
        flow.waistPiece S k v (flow.waistCoord S k T w) := by
  have hk : AnalyticAt ℂ (waistChart T) w := waist_chart_analytic T ⟨w,hw.1⟩
  have hz : waistChart T w ∈ 𝔻₀ := diskRead_mem _ _
  have hE := flow.waist_coord_analytic S k hw
  have he := flow.waist_coord_point S k hw
  have hs : flow.waistShare S k T w = S.weight k k (flow.waistCoord S k T w) := by
    rw [S.weight_at k k hw.2.2,he]
    rfl
  have ho (j) : (S.disk k).point (flow.waistCoord S k T w) ≠ (Y₀ x).prestable.marks j :=
    he.symm ▸ flow.waist_unmarked _ j
  obtain ⟨a,ha,ha',hp,hq⟩ := flow.lift_trace S k hc hw.2.2 ho
  have hl : flow.projection ∘ waistChart T =ᶠ[𝓝 w]
      flow.projection ∘ (a ∘ flow.waistCoord S k T) := by
    filter_upwards [(flow.waist_open S k T).eventually_mem hw,
      hE.continuousAt.eventually hp] with y hy hh
    exact (((R).left_inv hy.2.1).symm).trans hh.symm
  have hh (t) : DifferentiableAt ℝ (flow.Z hc t ∘ a) (flow.waistCoord S k T w) :=
    (((flow.Z_smooth hc t).contDiffAt (isOpen_ball.mem_nhds ha')).differentiableAt
      (by simp)).comp _ (ha.differentiableAt.restrictScalars ℝ)
  have hj : c₀ (Jv v) = Jₙ (c₀ v) := complex_rotation v
  rw [hs,waistTrace,flow.Z_branch hc (ha.comp hE) ha' hk hz hl,
    ← Function.comp_assoc,← Function.comp_assoc,trace_affine_comp hE (hh v) (hh (Jv v)),
    hq,hj,waistPiece,smul_eq_mul,mul_left_comm]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowLog

/-! Marked trace densities on every ordinary fibre chart. -/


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


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)

open Collision (stable_succ dimension_succ)
local notation "Yₛ" => Pieces.curve (domains h) i a₀
local notation "Sys" => System (Drop.forget h) (Yₛ)
variable (S : System (Drop.forget h) ((domains h).curve i (complexify (WP.dimension g n) x)))
  (k : Fin S.size)
local notation "H" => Patch.familyPoint (System.patch S k) (comparisons h)
  (And.left (MarkedFlow.valid flow))
  (dimension_succ h) (atlas h) (atlas (stable_succ h))
local notation "Q" => Patch.recover (System.patch S k) (comparisons h)
  (And.left (MarkedFlow.valid flow))
  (dimension_succ h) (atlas h) (atlas (stable_succ h))

open Drop Relative
local notation "φ" => leafLog (markedMetric h) (And.left (MarkedFlow.valid flow)) S k
local notation "Z₀" => (ver (Model (WP.dimension g n)) 1, ver (Model (WP.dimension g n)) Complex.I)

theorem MarkedFlow.lift_trace (hc : MarkedFlow.Control h i flow)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y₀ x).prestable.marks j) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b z ∧ b z ∈ ball (0 : ℂ) 1 ∧
      (∀ᶠ u in 𝓝 z, flow.projection (b u) = parametrization h (S.disk k) u) ∧
      ∀ s t, traceWedge (fderiv ℝ (flow.Z hc s ∘ b) z) (fderiv ℝ (flow.Z hc t ∘ b) z) =
        traceWedge (deformation Jₙ φ (c₀ s) (a₀,z))
          (deformation Jₙ φ (c₀ t) (a₀,z)) := by
  obtain ⟨w,hw,he⟩ := flow.projection_onto (parametrization h (S.disk k) z)
    (fun j hj => ho j ((param_point h (S.disk k)
      (ball_subset_ball (S.disk k).small_lt.le hz)).symm.trans (congrArg Surface.point hj)))
  obtain ⟨a,ha⟩ := flow.disk_reads hc S k hz hw he.symm
  obtain ⟨hb,hd,hp⟩ := flow.base_lift S k hz ha
  have hf := flow.log_eq S k hz ho ha
  have hh (s : V) : deformation Jₙ φ (c₀ s) (a₀,z) =
      deformation Jₙ (poincareLog (flow.branch a)) (c₀ s) (a₀,z) :=
    (beltrami_germ hf Z₀ (basePair Jₙ (c₀ s))).self_of_nhds
  refine ⟨_,hb,hd,hp,fun s t => ?_⟩
  rw [(flow.Z_near hc s ha).fderiv_eq,(flow.Z_near hc t ha).fderiv_eq, hh, hh]
  exact marked_wedge Jₙ ha.2 (c₀ s) (c₀ t)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

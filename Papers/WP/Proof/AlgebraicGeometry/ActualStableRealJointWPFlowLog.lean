import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowLeaf
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCentral

/-! The fibre logarithm equals the actual Poincaré logarithm near every ordinary lift. -/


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

open Drop
open Collision.FibrePatch
local notation "φ" => leafLog (markedMetric h) (And.left (MarkedFlow.valid flow)) S k

theorem MarkedFlow.log_eq (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y₀ x).prestable.marks j)
    (ha : flow.Reads w z (H) (Q) a) :
    φ =ᶠ[𝓝 (a₀,z)] poincareLog (flow.branch a) := by
  have hx := flow.valid.1
  have hr := S.regular_slices (comparisons h) hx (dimension_succ h) (atlas h)
    (atlas (stable_succ h))
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (S.patch k).observes_near (comparisons h) hx (dimension_succ h) (atlas h)
    (atlas (stable_succ h)) hd
  have hl := ((S.patch k).sheet_near (comparisons h) hx (dimension_succ h)
    (atlas h) (atlas (stable_succ h)) hd).1
  have he : ∀ᶠ p in 𝓝 (a₀,z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark (comparisons h) hx (dimension_succ h)
      (atlas h) (atlas (stable_succ h)) k hd t (ho t)
  have hy := continuous_fst.tendsto (a₀,z)
  filter_upwards [hy.eventually hr, hy.eventually (Patch.smooth_near hx inferInstance),
    (continuous_snd.tendsto (a₀,z)).eventually (isOpen_ball.eventually_mem hz),
    ht.eventually_nhds, he.eventually_nhds, hl.eventually_analyticAt,
    flow.read_area (uniformizes h) ha] with p hp hp' hp₁ hp₂ hp₃ hp₄ hp₅
  obtain ⟨_,hr'⟩ := hp₅
  let _ := hp'.2
  obtain ⟨f,hf,hg⟩ := Genus.actual_leaf hx S k hp'.1 hp hp₁ hp₄ hp₂ hp₃
  exact hg.unique (hr' f hf)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

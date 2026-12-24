import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEntropy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinSpecial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPlot

/-! Actual marked comparisons identify the points of a Cartesian smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion
variable {T : Scheme.{0}} {F : StableMarkedCurveFamily T g n} {s : Point T}
local notation "p" => F.prestable.projection
local notation "o" => IsLocalRing.closedPoint ℂ

structure Over (R : StableMarkedCurveFamily k₀ g n) (F : StableMarkedCurveFamily T g n)
    (s : Point T) where
  u : R.prestable.curve ⟶ F.prestable.curve
  cart : IsPullback u R.prestable.projection F.prestable.projection s
  mark : ∀ i, R.prestable.marks i ≫ u = s ≫ F.prestable.marks i

variable {R} (H : Over R F s)

omit [Smooth R.prestable.projection] in
theorem Over.base (x : Surface hr R) : (x.point ≫ H.u) ≫ p = s := by
  rw [Category.assoc,H.cart.w,← Category.assoc,x.ground,Category.id_comp]

omit [Smooth R.prestable.projection] in
theorem Over.injective {x y : Surface hr R} (h : x.point ≫ H.u = y.point ≫ H.u) :
    x = y := Surface.ext (H.cart.hom_ext h (x.ground.trans y.ground.symm))

omit [Smooth R.prestable.projection] in
include H in
theorem Over.exists_point (x : Point F.prestable.curve) (hx : x ≫ p = s) :
    ∃ y : Surface hr R, y.point ≫ H.u = x := by
  have h : x ≫ p = 𝟙 _ ≫ s := hx.trans (Category.id_comp _).symm
  exact ⟨⟨H.cart.lift x _ h,H.cart.lift_snd _ _ _⟩,H.cart.lift_fst _ _ _⟩

include H in
theorem Over.smooth : Smooth (pullback.snd p s) := by
  let e := H.cart.isoPullback
  have he : e.inv ≫ R.prestable.projection = pullback.snd p s := H.cart.isoPullback_inv_snd
  rw [← he]
  infer_instance

omit [Smooth R.prestable.projection] in
theorem disk_plot (D : Disk R.prestable.projection) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    Brody.Plot D.point z := by
  refine ⟨D.U,D.affine,D.j,D.localPoint,?_,Eventually.of_forall fun _ => rfl⟩
  have h := D.A.analytic _ (D.inside _ (ball_subset_closedBall hz))
  have ha : AnalyticAt ℂ D.coord z := D.coord_analytic
  filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually h] with w hw hw' t
  exact (hw' t).comp hw

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinQuota

/-! Change of variables from an arbitrary algebraic disk to an annulus. -/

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
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

variable (A : Band hr R)
open Cylinder
local notation "Ω" => Band.regular R A
local notation "K" => Cylinder.kernel A.level
local notation "f" => A.read ∘ parametrization hr (Dₖ)

def zone := interior {z | z ∈ ball (0 : ℂ) (Dₖ).small.r ∧
    DifferentiableAt ℂ (f) z ∧ (f) z ∈ (Ω) ∧
    A.value ((f) z) = parametrization hr (Dₖ) z}

theorem zone_point {z : ℂ} (h : z ∈ zone R S k A) :
    z ∈ ball (0 : ℂ) (Dₖ).small.r ∧ DifferentiableAt ℂ (f) z ∧
    (f) z ∈ (Ω) ∧ (A.value ((f) z)).point = (Dₖ).point z := by
  obtain ⟨hz,hd,hm,he⟩ := interior_subset h
  exact ⟨hz,hd,hm,(congrArg Surface.point he).trans
    (param_point hr (Dₖ) (ball_subset_ball (Dₖ).small_lt.le hz))⟩

theorem zone_injective : InjOn (f) (zone R S k A) := by
  intro z hz w hw he
  obtain ⟨hz',_,_,hz''⟩ := zone_point R S k A hz
  obtain ⟨hw',_,_,hw''⟩ := zone_point R S k A hw
  exact (Dₖ).inj (ball_subset_closedBall (ball_subset_ball (Dₖ).small_lt.le hz'))
    (ball_subset_closedBall (ball_subset_ball (Dₖ).small_lt.le hw'))
    ((hz''.symm.trans (congrArg (fun t => (A.value t).point) he)).trans hw'')

def strip (z : ℂ) := (zone R S k A).indicator
  (fun w => Complex.normSq (deriv (f) w) * slice R S k A ((f) w)) z

theorem strip_nonneg (z : ℂ) : 0 ≤ strip R S k A z :=
  indicator_nonneg (fun _ _ => mul_nonneg (Complex.normSq_nonneg _)
    (slice_nonneg R S k A _)) z

theorem strip_int : Integrable (strip R S k A) ∧
    (∫ z, strip R S k A z) ≤ ∫ w, slice R S k A w := by
  have hs : MeasurableSet (zone R S k A) := isOpen_interior.measurableSet
  obtain ⟨hi,hj⟩ := plane_bound hs (fun _ hz => (zone_point R S k A hz).2.1)
    (zone_injective R S k A) (slice_int R S k A) (slice_nonneg R S k A)
  refine ⟨(integrable_indicator_iff hs).mpr hi,?_⟩
  unfold strip
  rwa [integral_indicator hs]

theorem strip_sum : (∑ i, ∫ z, strip R S i A z) ≤ 8 * π :=
  (Finset.sum_le_sum fun i _ => (strip_int R S i A).2).trans (slice_sum R S A)

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

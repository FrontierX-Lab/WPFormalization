import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandArea

/-! Measurability of the global entropy integrand in all genera. -/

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

omit [Smooth R.prestable.projection] in
theorem nonnegative (z : ℂ) : 0 ≤ Wₖ z := by
  by_cases hz : z ∈ tsupport (Wₖ)
  · have hw := S.weight_inner k hz
    rw [S.weight_at k k hw]
    exact div_nonneg ((Dₖ).cutoff_nonneg _)
      (S.total_pos ((Dₖ).ground_eq
        (ball_subset_closedBall (ball_subset_ball (Dₖ).small_lt.le hw)))).le
  exact le_of_eq (image_eq_zero_of_notMem_tsupport hz).symm

omit [Smooth R.prestable.projection] in
theorem cell_point {z : ℂ} (hw : z ∈ tsupport (Wₖ)) (hne : z ≠ 0) :
    z ∈ ball (0 : ℂ) (Dₖ).r ∧ ∀ j, (Dₖ).point z ≠ R.prestable.marks j := by
  have hz := ball_subset_ball (Dₖ).small_lt.le (S.weight_inner k hw)
  exact ⟨hz,fun j hj => hne ((S.patch k).isolated _ (ball_subset_closedBall hz) j hj)⟩

def entropy (z : ℂ) := Wₖ z * (|fibreRatio μ (S.patch k) U z| *
  Real.exp (hyperbolicLog hr U (Dₖ) z))

theorem entropy_nonneg (z : ℂ) : 0 ≤ entropy μ U R S k z :=
  mul_nonneg (nonnegative R S k z) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

theorem entropy_measurable : Measurable (entropy μ U R S k) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℂ)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  by_cases h' : u ∈ tsupport (Wₖ)
  · obtain ⟨hv,hp⟩ := cell_point R S k (z := u) h' hu
    have he := (ratio_smooth μ (S.patch k) U hv hp).continuousAt.abs
    have he' := (hyperbolic_smooth (S.patch k) U hv hp).continuousAt.rexp
    exact (S.weight_smooth k k).continuous.continuousAt.mul (he.mul he')
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem h'] with w hw
  rw [entropy,image_eq_zero_of_notMem_tsupport hw,zero_mul]

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

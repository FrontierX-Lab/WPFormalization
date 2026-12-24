import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinIntegrand

/-! Domination of the actual hyperbolic entropy by the logarithmic disk kernel. -/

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
local notation "Ω" => Band.regular R A
local notation "f" => A.read ∘ parametrization hr (Dₖ)

def covers (b : ℝ) (D : Patch (forget hr) R) (z : ℂ) : Prop :=
  let u := A.read ∘ parametrization hr D.disk
  AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ u z ∈ (Ω) ∧
    (∀ᶠ y in 𝓝 z, A.value (u y) = parametrization hr D.disk y) ∧ ordinaryBand R A (u z) ∧
    Real.exp (fibreRatio μ D U z) * Real.exp (hyperbolicLog hr U D.disk z) ≤
      b * (Complex.normSq (deriv u z) / Complex.normSq (u z))

theorem strip_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) (Dₖ).small.r)
    (hd : AnalyticAt ℂ (f) z) (hu : (f) z ∈ (Ω))
    (he : ∀ᶠ y in 𝓝 z, A.value ((f) y) = parametrization hr (Dₖ) y) :
    strip R S k A z = Complex.normSq (deriv (f) z) *
      (S.weight k k z * Cylinder.kernel A.level ((f) z)) := by
  have hm : z ∈ zone R S k A := by
    apply mem_interior_iff_mem_nhds.mpr
    have hop : IsOpen (Ω) := isOpen_interior
    filter_upwards [isOpen_ball.eventually_mem hz,hd.eventually_analyticAt,
      hd.continuousAt.eventually (hop.eventually_mem hu),he] with y hy ha hb hc
    exact ⟨hy,ha.differentiableAt,hb,hc⟩
  rw [strip,indicator_of_mem hm,slice,indicator_of_mem hu,quota,
    (zone_point R S k A hm).2.2.2,S.weight_at k k hz]

theorem entropy_le {B b : ℝ} (hB : 0 ≤ B) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (Dₖ).small.r)
    (hl : -B ≤ fibreRatio μ (S.patch k) U z)
    (h : covers μ U R A b (S.patch k) z) :
    entropy μ U R S k z ≤ Cylinder.cost B b * strip R S k A z := by
  obtain ⟨hd,hn,hu,he,ho,hb⟩ := h
  have hm := band_area U R A (Dₖ) (ball_subset_ball (Dₖ).small_lt.le hz)
    hd.differentiableAt hn he ho
  have hi := Cylinder.entropy_bound hB (Complex.normSq_nonneg _) (Real.exp_pos _).le hl
    (show 0 ≤ depth R A ((f) z) from abs_nonneg _) hb hm
  rw [strip_eq R S k A hz hd hu he]
  refine (mul_le_mul_of_nonneg_left hi (nonnegative R S k z)).trans_eq ?_
  unfold Cylinder.kernel depth
  ring

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

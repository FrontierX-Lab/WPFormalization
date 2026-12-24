import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBand

/-! An integrable weight estimate with no control of the number of disks. -/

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

def slice (w : ℂ) := (Ω).indicator (fun y => quota R S k A y * K y) w

theorem slice_nonneg (w : ℂ) : 0 ≤ slice R S k A w :=
  indicator_nonneg (fun y _ => mul_nonneg (quota_nonneg R S k A y) (kernel_nonneg _ _)) w

theorem slice_int : Integrable (slice R S k A) := by
  have hm : MeasurableSet (Ω) := isOpen_interior.measurableSet
  unfold slice
  rw [integrable_indicator_iff hm]
  have hc : ContinuousOn (quota R S k A) (Ω) :=
    fun _ hw => (quota_continuous R S k A hw).continuousWithinAt
  apply (kernel_integrable A.level).integrableOn.mono'
    ((hc.aemeasurable hm).aestronglyMeasurable.mul
      (kernel_integrable _).aestronglyMeasurable.restrict)
  filter_upwards with w
  have h₁ := kernel_nonneg A.level w
  have h₂ : quota R S k A w ≤ 1 := by
    rw [← quota_unity R S A w]
    exact Finset.single_le_sum (fun j _ => quota_nonneg R S j A w) (Finset.mem_univ _)
  change ‖quota R S k A w * K w‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (quota_nonneg R S k A w) h₁)]
  exact mul_le_of_le_one_left h₁ h₂

theorem slice_sum : (∑ i, ∫ z, slice R S i A z) ≤ 8 * π := by
  rw [← integral_finsetSum _ (fun i _ => slice_int R S i A),← kernel_integral A.level]
  refine integral_mono (integrable_finsetSum _ (fun i _ => slice_int R S i A))
    (kernel_integrable _) ?_
  intro w
  by_cases hw : w ∈ (Ω)
  · simp only [slice,indicator_of_mem hw,← Finset.sum_mul,quota_unity,one_mul,le_refl]
  simp only [slice,indicator_of_notMem hw,Finset.sum_const_zero]
  exact kernel_nonneg _ _

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

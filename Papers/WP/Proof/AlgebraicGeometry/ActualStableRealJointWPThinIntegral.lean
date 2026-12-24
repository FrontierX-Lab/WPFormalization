import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinDomination

/-! A uniform entropy cap in terms of the number and metric size of logarithmic charts. -/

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

theorem entropy_bands {ι : Type} [Fintype ι] (E : ι → Band hr R)
    {B b : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hl : ∀ (D : Patch (forget hr) R) {z : ℂ},
      z ∈ ball (0 : ℂ) D.disk.r → (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      -B ≤ fibreRatio μ D U z)
    (h : ∀ (D : Patch (forget hr) R) {z : ℂ},
      z ∈ ball (0 : ℂ) D.disk.r → (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      ∃ j, covers μ U R (E j) b D z) :
    (∀ k, Integrable (entropy μ U R S k)) ∧
      (∑ k, ∫ z, entropy μ U R S k z) ≤
        Cylinder.cost B b * (Fintype.card ι * (8 * π)) := by
  let F := fun k z => ∑ j, strip R S k (E j) z
  have hi k : Integrable (F k) := integrable_finsetSum _ fun j _ =>
    (strip_int R S k (E j)).1
  have hc := Cylinder.cost_nonneg hB hb
  have he k : ∀ᵐ z, entropy μ U R S k z ≤ Cylinder.cost B b * F k z := by
    have h₀ : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (0 : ℂ))
    filter_upwards [h₀] with z hz
    by_cases hw : z ∈ tsupport (S.weight k k)
    · obtain ⟨ht,ho⟩ := cell_point R S k hw hz
      obtain ⟨j,hj⟩ := h (S.patch k) ht ho
      exact (entropy_le μ U R S k (E j) hB (S.weight_inner k hw)
        (hl _ ht ho) hj).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => strip_nonneg R S k (E j) z)
            (Finset.mem_univ j)) hc)
    rw [entropy,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    exact mul_nonneg hc (Finset.sum_nonneg fun j _ => strip_nonneg R S k (E j) z)
  have hf k : Integrable (entropy μ U R S k) := by
    apply ((hi k).const_mul (Cylinder.cost B b)).mono'
      (entropy_measurable μ U R S k).aestronglyMeasurable
    filter_upwards [he k] with z hz
    rwa [Real.norm_of_nonneg (entropy_nonneg μ U R S k z)]
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∑ k, ∫ z, Cylinder.cost B b * F k z :=
      Finset.sum_le_sum fun k _ => integral_mono_ae (hf k) ((hi k).const_mul _) (he k)
    _ ≤ _ := by
      simp_rw [integral_const_mul,← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hc
      unfold F
      simp_rw [integral_finsetSum _ (fun j _ => (strip_int R S _ (E j)).1)]
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun j _ => strip_sum R S (E j)).trans_eq (by simp)

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

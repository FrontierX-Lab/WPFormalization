import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreCovariance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTruncate

/-! The compact representatives of the base class and the third fibre coefficient. -/

noncomputable section
set_option autoImplicit false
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
namespace Drop.Genus

attribute [local instance] finiteType
open scoped Real
open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
open Extension

theorem normalized_base (U : Potential hr 0) (j : ℕ) :
    cuspClass hr ((2 * π ^ 2 : ℝ)⁻¹ • (U.compactForm (canonicalHeight hr) j)) =
      StableReal.Joint.logarithmic hr := by
  have he := U.compact_class (canonicalHeight hr) j
  unfold cuspClass at *
  rw [map_smul,he,inv_smul_smul₀ (by positivity)]

section

private theorem base_square {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w t : E) :
    actualRealContinuousWedge 2 2 α α ![u, v, w, t] =
      2 * pfFour (fun a b => α ![a, b]) u v w t := by
  rw [Four.wedge,pfFour]
  ring

private theorem remove_mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (f : E → E → ℝ)
    (hf : ∀ a b, α ![a, b] = (2 * π ^ 2 : ℝ)⁻¹ * f a b)
    (u v w t : E) :
    6 * (pfFour f u v w t / (16 * fibreVolume 3 0)) =
      π ^ 3 * (3 / 16 * actualRealContinuousWedge 2 2 α α ![u, v, w, t]) := by
  rw [base_square]
  simp only [pfFour,hf]
  norm_num [fibreVolume]
  field_simp
  ring

end

local notation "ξ" => complexify (WP.dimension g n)

set_option maxHeartbeats 1500000 in
-- Simultaneous comparison of the normalized base truncation and the moving metric.
theorem genus_three_corrected (h : 2 < 2 * g + n) (hg : g = 3) (hn : n = 0) :
    ∃ B : ℕ → FormTwo h,
      (∀ j, cuspClass h (B j) = StableReal.Joint.logarithmic h) ∧
      ∀ (i : Index (families h)) (p : RealModel (WP.dimension g n)) (hp : p ∈ smoothOpen h i),
      letI := hp.2
      ∃ S : Forget.Fibre.System (forget h) ((domains h).curve i (ξ p)),
      ∀ᶠ j in atTop, ∀ u v w t : RealModel (WP.dimension g n),
        π ^ 3 * ((∑ k, ∫ z : ℂ, diskCube hp.1 S k (approximation (markedMetric h) j)
            (ξ u) (ξ v) (ξ w) (ξ t) z) - 3 / 16 * actualRealContinuousWedge 2 2
             ((B j).val.val i p) ((B j).val.val i p) ![u, v, w, t]) =
          6 * (∑ k, ∫ z, diskCovariance hp.1 S k (ξ u) (ξ v) (ξ w) (ξ t) z) := by
  obtain ⟨μ,hμ⟩ := thick_metric h
  obtain ⟨W,hW⟩ := adapted_windows (frames h) h
  let N := markedScalar μ hW (flat_nodes h hμ)
  let U := N.metrics.connections.potential 0
  let H := canonicalHeight h
  let B : ℕ → FormTwo h := fun j => (2 * π ^ 2 : ℝ)⁻¹ • U.compactForm H j
  refine ⟨B,normalized_base U,?_⟩
  intro i p hp
  let _ := hp.2
  obtain ⟨S,hS⟩ := marked_levi_trace μ hW hp
  refine ⟨S,?_⟩
  filter_upwards [hyperbolic_covariance hp.1 S hn,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (H.value i p + 1))] with j hj ht u v w t
  let T (a b) := nativeTrace hp.1 S (ξ a) (ξ b)
  have he (a b) : (B j).val.val i p ![a, b] = (2 * π ^ 2 : ℝ)⁻¹ * T a b := by
    change (2 * π ^ 2 : ℝ)⁻¹ * (U.compactForm H j).val.val i p ![a, b] = _
    rw [U.compact_apply H j i hp ht]
    rw [N.metrics.connections.derivative 0 i hp]
    exact congrArg ((2 * π ^ 2 : ℝ)⁻¹ * ·) ((N.curvature_apply i hp a b).trans (hS a b))
  have hh := remove_mean ((B j).val.val i p) T he u v w t
  rw [mul_sub,hj,show fibreVolume g n = fibreVolume 3 0 by rw [hg,hn],mul_add,← hh]
  exact add_sub_cancel_left _ _

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

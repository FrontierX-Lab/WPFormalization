import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSquareDir
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspInverseScale

/-! Local integrability of a bounded squared variation against the cusp weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open MeasureTheory
open scoped Real ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s



open Boundary

theorem limited_scale (hr : 0 < r) (hu : Regular a r r u)
    (hb : Limited a r r u) :
    ∃ t > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * u (a, z) ^ 2)
      (ball (0 : ℂ) t) := by
  obtain ⟨s, hs, hi⟩ := inverse_scale
  obtain ⟨M, _, hm⟩ := hb
  let t := min r (s / 2)
  have ht : t ≤ r := min_le_left _ _
  have ht' : t < s := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs)
  have hm' := hi.mono_set (closedBall_subset_ball ht')
  have h : AEStronglyMeasurable (fun z => u (a, z) ^ 2) (volume.restrict (D t)) := by
    refine disk_measurable ?_
    intro z hz hn
    have hc := hu a (mem_closedBall_self hr.le) z (closedBall_subset_closedBall ht hz) hn
    exact (hc.self_of_nhds.continuousAt.comp (f := fun z => (a, z))
      (continuousAt_const.prodMk_nhds continuousAt_id)).pow 2
  refine ⟨t, lt_min hr (half_pos hs), ?_⟩
  apply IntegrableOn.mono_set _ ball_subset_closedBall
  refine (hm'.norm.mul_const (M ^ 2)).mono' (hm'.aestronglyMeasurable.mul h) ?_
  filter_upwards [disk_ae t] with z hz
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hm a (mem_ball_self hr) z (closedBall_subset_closedBall ht hz.1) hz.2) 2) (norm_nonneg _)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

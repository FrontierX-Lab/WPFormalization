import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShieldGreen

/-! Integrability on a compact test follows from the local weighted estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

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


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

theorem scale_near (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z)
    (ball (0 : ℂ) r)) :
    ∃ r > 0, IntegrableOn f (closedBall (0 : ℂ) r) ∧
      IntegrableOn (fun z => cost z * f z) (closedBall (0 : ℂ) r) := by
  obtain ⟨r, hr, hi⟩ := hi
  let t := min r 1 / 2
  have ht : 0 < t := by unfold t; positivity
  have hs : t < min r 1 := half_lt_self (by positivity)
  have hi' := hi.mono_set (closedBall_subset_ball (hs.trans_le (min_le_left _ _)))
  have hc : Continuous radialScale := (Real.continuous_mul_log.comp continuous_norm).pow 2
  have h : IntegrableOn f (closedBall (0 : ℂ) t) := by
    apply (hi'.mul_continuousOn hc.continuousOn (isCompact_closedBall _ _)).congr
    filter_upwards [disk_ae t] with z hz
    have hn := norm_ne_zero_iff.mpr hz.2
    have hl := Real.log_neg (norm_pos_iff.mpr hz.2)
      ((mem_closedBall_zero_iff.mp hz.1).trans_lt (hs.trans_le (min_le_right _ _)))
    have ha : radialScale z ≠ 0 := pow_ne_zero _ (mul_ne_zero hn hl.ne)
    change (radialScale z)⁻¹ * f z * radialScale z = f z
    field_simp
  refine ⟨t, ht, h, ?_⟩
  apply (h.add hi').congr
  filter_upwards with z
  rw [Pi.add_apply, cost, add_mul, one_mul]

theorem test_integrable (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z) (ball (0 : ℂ) r)) :
    IntegrableOn f (tsupport w) ∧ Integrable (fun z => f z * dd w z) := by
  obtain ⟨r, hr, h, _⟩ := scale_near hi
  have hk : IsCompact (tsupport w) := hw.compact
  have hc : ContinuousOn f (tsupport w \ ball (0 : ℂ) r) := by
    intro z hz
    have hn : z ≠ 0 := by rintro rfl; exact hz.2 (mem_ball_self hr)
    exact (hf z hz.1 hn).self_of_nhds.continuousAt.continuousWithinAt
  have ht : IntegrableOn f (tsupport w) := by
    apply (h.union (hc.integrableOn_compact (hk.diff isOpen_ball))).mono_set
    exact fun _ hz => or_iff_not_imp_left.mpr fun he => ⟨hz, fun h => he (ball_subset_closedBall h)⟩
  refine ⟨ht, (ht.mul_continuousOn (g' := dd w) ?_ hk).integrable_of_forall_notMem_eq_zero ?_⟩
  · exact fun _ _ => (dd_cont hw.smooth.contDiffAt).continuousAt.continuousWithinAt
  intro z hz
  rw [dd_outside hz, mul_zero]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

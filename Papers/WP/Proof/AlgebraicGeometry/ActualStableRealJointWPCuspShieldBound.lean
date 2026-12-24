import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspTestIntegral

/-! A common integrable majorant for the dual Green integrals. -/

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

theorem shield_bound (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z) (ball (0 : ℂ) r)) :
    ∃ (N : ℕ) (H : ℂ → ℝ), Integrable H ∧
      ∀ j z, ‖f z * dd (shield w (N + j)) z‖ ≤ H z := by
  obtain ⟨r, hr, _, hc⟩ := scale_near hi
  obtain ⟨M, hm, hM⟩ := cutoff_cost hw
  obtain ⟨N, hN⟩ := shield_outer hw hr
  let A := (closedBall (0 : ℂ) r).indicator fun z => M * ‖cost z * f z‖
  have ha : Integrable A :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (hc.norm.const_mul M)
  let G := fun z => ‖f z * dd w z‖
  have hg : Integrable G := (test_integrable hw hf hi).2.norm
  have hA (z) : 0 ≤ A z :=
    indicator_nonneg (fun _ _ => mul_nonneg hm (norm_nonneg _)) z
  refine ⟨N, A + G, ha.add hg, ?_⟩
  intro j z
  rw [Pi.add_apply]
  by_cases hz : z ∈ tsupport (shield w (N + j))
  · obtain ⟨hz', hn⟩ := shield_support w _ hz
    by_cases h : z ∈ ball (0 : ℂ) r
    · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      rw [show A z = _ from indicator_of_mem (ball_subset_closedBall h)
        (fun z => M * ‖cost z * f z‖), norm_mul, norm_mul, Real.norm_of_nonneg
        (zero_le_one.trans (cost_ge z)), ← mul_assoc, mul_comm (M * cost z)]
      exact mul_le_mul_of_nonneg_left (hM _ (by positivity) z hz' hn) (norm_nonneg _)
    rw [hN j z ⟨hz', h⟩]
    exact le_add_of_nonneg_left (hA z)
  rw [dd_outside hz, mul_zero, norm_zero]
  exact add_nonneg (hA z) (norm_nonneg _)

theorem shield_right (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) (j : ℕ) :
    Integrable (fun z => f z * dd (shield w j) z) := by
  have hs : FibreIntegral.Test (shield w j) :=
    ⟨hw.smooth.mul (annulus_smooth (by positivity)), hw.compact.mul_right⟩
  have hk : IsCompact (tsupport (shield w j)) := hs.compact
  have hc : ContinuousOn f (tsupport (shield w j)) :=
    fun z hz => (hf z (shield_support w j hz).1 (shield_support w j hz).2).self_of_nhds.continuousAt
      |>.continuousWithinAt
  refine ((hc.integrableOn_compact hk).mul_continuousOn
    (g' := dd (shield w j)) ?_ hk).integrable_of_forall_notMem_eq_zero ?_
  · exact fun _ _ => (dd_cont hs.smooth.contDiffAt).continuousAt.continuousWithinAt
  intro z hz
  rw [dd_outside hz, mul_zero]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

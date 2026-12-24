import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAreaControl

/-! The fixed vertical logarithm has zero derivative along every base direction. -/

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

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r
def verticalLog (u : E × ℂ → ℝ) (p : E × ℂ) := -u p - 2 * Real.log ‖p.2‖

theorem vertical_smooth {p : E × ℂ} (h : ContDiffAt ℝ ∞ u p) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (verticalLog u) p :=
  h.neg.sub (contDiffAt_const.mul
    ((contDiffAt_snd.norm ℝ hp).log (norm_ne_zero_iff.mpr hp)))

theorem vertical_deriv {p : E × ℂ} (h : ContDiffAt ℝ ∞ u p) (hp : p.2 ≠ 0) (b : E) :
    baseDir b (verticalLog u) p = -baseDir b u p := by
  have hf : HasFDerivAt (fun x : E => (x, p.2)) (ContinuousLinearMap.inl ℝ E ℂ) p.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hd := ((vertical_smooth h hp).differentiableAt (by simp)).hasFDerivAt.comp p.1 hf
  have hd' := ((h.differentiableAt (by simp)).hasFDerivAt.comp p.1 hf).neg.sub_const
    (2 * Real.log ‖p.2‖)
  exact congrArg (fun F : E →L[ℝ] ℝ => F b) (hd.unique hd')

theorem vertical_bound (hr : 0 < r) (hu : Regular a r r u) (h : Varies a r r u)
    (hj : ∀ n b, Jet a r r n (baseDir b u)) (n : ℕ) :
    Envelope a r (logControl fun z => u (a, z)) n (verticalLog u) := by
  induction n with
  | zero =>
    obtain ⟨k, hk, hv⟩ := variation_fixed hr h
    refine ⟨⟨k + 1, by positivity, ?_⟩, fun y hy z hz hn =>
      vertical_smooth (hu _ (ball_subset_closedBall hy) _ hz hn).self_of_nhds hn⟩
    intro y hy z hz hn
    have he : verticalLog u (y, z) =
        verticalLog u (a, z) - (u (y, z) - u (a, z)) := by unfold verticalLog; ring
    rw [he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add le_rfl (hv _ hy _ hz hn)).trans
    change ‖verticalLog u (a, z)‖ + k ≤ (k + 1) * ‖1 + ‖verticalLog u (a, z)‖‖
    rw [Real.norm_of_nonneg (show 0 ≤ 1 + ‖verticalLog u (a, z)‖ by positivity)]
    nlinarith [norm_nonneg (verticalLog u (a, z))]
  | succ n ih =>
    refine ⟨ih, fun b => ?_⟩
    apply ((jet_bound le_rfl (hj n b)).neg.mono (log_one _)).congr
    intro y hy z hz hn
    filter_upwards [hu _ (ball_subset_closedBall hy) _ hz hn,
      (continuous_snd.tendsto (y, z)).eventually (eventually_ne_nhds hn)] with p hp hp'
    exact (vertical_deriv hp hp' b).symm

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

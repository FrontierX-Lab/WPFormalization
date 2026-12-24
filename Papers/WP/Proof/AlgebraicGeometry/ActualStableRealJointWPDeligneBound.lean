import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneValue

/-! A change of fibre produces exactly the determinant jump. Node-flat metrics yield bounded
  weights. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

variable {hr} (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
  (hW : AdaptedWindows W)

theorem deligneValue_invariant : InvariantDifference hr 0 (deligneValue μ hW) := by
  intro a x hx hs
  have h := (referenceMetrics hr).transform hr 0 a (c₀ x) ⟨hx, (valid_iff hr _ _).mpr hs⟩
  have e := deligneValue_change μ hW a (c₀ x) hx (by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hs)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h e
  rw [show SmoothCurves.jump hr 0 a (c₀ x) =
      2 * π ^ 2 * normJump hr (detLine R₀ (frames hr)) a (c₀ x) by
    simp [SmoothCurves.jump]] at h
  change deligneValue μ hW a.i x - _ = deligneValue μ hW a.j ((c₀).symm
    (a.branch.change (c₀ x))) - _
  rw [e]
  change _ - (referenceMetrics hr).weight 0 ((complexAtlas hr).source a) x = _
  rw [h, add_sub_add_right_eq_sub]
  rfl

open Extension

theorem deligneValue_germ (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    (i : Idx) {p : V} (hp : p ∈ (charts hr).C.chart i) :
    ∃ f : V → ℝ, ContDiffAt ℝ ∞ f p ∧
      ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → deligneValue μ hW i x = f x := by
  have ha := across_readings hr μ hf hW (readings_actual hr hd μ hf W hW)
  let v := value hr μ hW ha i
  have hv : ContDiffAt ℝ ∞ v (c₀ p) := smooth_at hr μ hW ha hp
  have hn : v (c₀ p) ≠ 0 := (value_at hr μ hW ha hp).1.ne'
  refine ⟨fun x => 2 * π ^ 2 * Real.log (v (c₀ x)),
    contDiffAt_const.mul ((hv.log hn).comp p (c₀).contDiff.contDiffAt), ?_⟩
  filter_upwards with x hs
  rw [deligneValue_eq μ hW i hs]
  exact congrArg (fun t => 2 * π ^ 2 * Real.log t) ((value_at hr μ hW ha hs.1).2 hs.2).symm

theorem deligneValue_bound (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    (i : Idx) {p : V} (hp : p ∈ (charts hr).C.chart i) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖deligneValue μ hW i x‖ ≤ B := by
  obtain ⟨f, hs, he⟩ := deligneValue_germ μ hW hd hf i hp
  refine ⟨‖f p‖ + 1, ?_⟩
  filter_upwards [he, hs.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))]
    with x h hx hu
  rw [h hu]
  exact hx.le

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

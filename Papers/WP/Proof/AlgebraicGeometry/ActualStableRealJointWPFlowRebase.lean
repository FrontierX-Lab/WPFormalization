import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowMoving

/-! The same regularity after a local analytic change of source chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


variable {a : ℂ} {r : ℝ} {χ : ℂ → ℂ} {J : E → ℂ ≃ₜ ℂ}
local notation "T₀" => adjustmentSupport a r

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable (P : E →L[ℂ] F) (b : ℂ → F) (f : F → ℂ)

theorem Centered.smooth_chart (h : Centered x H) (hw : Working x H 𝔻₀) (hz : a ∈ 𝔻₀)
    {D : ℂ → ℂ} (hD : AnalyticAt ℂ D a) (hd : deriv D a ≠ 0)
    (ha : AnalyticAt ℂ f (P x + b (D a))) (hb : ∀ᶠ t in 𝓝 (D a), ContDiffAt ℝ ∞ b t)
    (h₀ : ∀ᶠ t in 𝓝 (D a), offset P b f x t = t)
    (he : ∀ᶠ q in 𝓝 (x, a), Post H (fun y => offset P b f y ∘ D) q) :
    ∀ᶠ q in 𝓝 (x, a), ContDiffAt ℝ ∞ (Function.uncurry H) q := by
  let L := HasStrictDerivAt.localInverse D (deriv D a) a hD.hasStrictDerivAt hd
  have hl : AnalyticAt ℂ L (D a) := hD.analyticAt_localInverse hd
  have hi : ∀ᶠ t in 𝓝 a, L (D t) = t := hD.hasStrictDerivAt.eventually_left_inverse hd
  have hi' : ∀ᶠ t in 𝓝 (D a), D (L t) = t := hD.hasStrictDerivAt.eventually_right_inverse hd
  let g := fun y => offset P b f y ∘ D
  have hg : ContinuousAt (Function.uncurry g) (x, a) := by
    apply ha.continuousAt.comp (x := (x, a)) (f := fun q : E × ℂ => P q.1 + b (D q.2))
    exact (P.continuous.continuousAt.comp continuousAt_fst).add
      (hb.self_of_nhds.continuousAt.comp (f := fun q : E × ℂ => D q.2)
        (hD.continuousAt.comp (f := Prod.snd) (x := (x, a)) continuousAt_snd))
  have hg' : Tendsto (Function.uncurry g) (𝓝 (x, a)) (𝓝 (D a)) := by
    simpa only [show Function.uncurry g (x, a) = D a from h₀.self_of_nhds] using hg.tendsto
  apply h.smooth_moving P (b ∘ D) (L ∘ f) hw hz
  · exact hl.comp_of_eq ha h₀.self_of_nhds
  · filter_upwards [hD.eventually_analyticAt, hD.continuousAt.eventually hb] with t ht ht'
    exact ht'.comp _ (ht.contDiffAt.restrict_scalars ℝ)
  · filter_upwards [hi, hD.continuousAt.eventually h₀] with t ht ht'
    change L (offset P b f x (D t)) = t
    rw [ht', ht]
  filter_upwards [he, (hg'.eventually hi').eventually_nhds,
    hg'.eventually
      (hl.continuousAt.eventually (show ∀ᶠ z in 𝓝 (L (D a)), AnalyticAt ℂ D z from by
        rw [hi.self_of_nhds]; exact hD.eventually_analyticAt))] with q hq hq' h₂
  obtain ⟨B, hB, hB'⟩ := hq
  refine ⟨B ∘ D, hB.comp_of_eq h₂ hq'.self_of_nhds, ?_⟩
  have ht : Tendsto (fun z => (q.1, z)) (𝓝 q.2) (𝓝 q) :=
    continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  filter_upwards [hB', ht.eventually hq'] with w hw' h₃
  exact hw'.trans (congrArg B h₃.symm)

end WP.Analysis.PlanarRegularity.Beltrami

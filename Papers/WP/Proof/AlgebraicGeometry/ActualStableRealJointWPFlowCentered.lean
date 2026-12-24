import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowShift

/-! Transport of the fixed-center regularity to the modified maps. -/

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

structure Centered (x : E) (H : E → ℂ → ℂ) : Prop where
  disk : ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, H y w = (u w).val
  hol : ∀ᶠ q : E × ℂ in 𝓝 (x, (0 : ℂ)), DifferentiableAt ℂ (H q.1) q.2
  smooth : ∀ᶠ q : E × ℂ in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ∞ (Function.uncurry H) q

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem Centered.shift (h : Centered x H) (ht : T₀ ⊆ 𝔻₀) (h₀ : 0 ∉ T₀)
    (hj : ∀ᶠ y in 𝓝 x, ∀ z ∉ T₀, J y z = z) : Centered x (shifted H J) := by
  have he : Function.uncurry (shifted H J) =ᶠ[𝓝 (x, (0 : ℂ))] Function.uncurry H := by
    have hk : IsClosed T₀ := isClosed_closedBall
    filter_upwards [continuousAt_fst.eventually hj, continuousAt_snd.eventually
      (hk.isOpen_compl.eventually_mem h₀)] with q hy hz
    exact congrArg (H q.1) (hy q.2 hz)
  constructor
  · filter_upwards [h.disk, hj] with y hy hy'
    obtain ⟨hz, u, hu⟩ := hy
    have hs (z) : z ∈ 𝔻₀ ↔ J y z ∈ 𝔻₀ :=
      support_invariant (T := 𝔻₀) (e := J y) (fun _ hw => hy' _ (mt (@ht _) hw)) z
    let v : ↥𝔻₀ ≃ₜ ↥𝔻₀ := (J y).subtype hs
    refine ⟨?_, v.trans u, fun w => hu (v w)⟩
    exact (congrArg (H y) (hy' 0 h₀)).trans hz
  · filter_upwards [h.hol, he.eventuallyEq_nhds] with q hq hq'
    apply hq.congr_of_eventuallyEq
    exact hq'.comp_tendsto (continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto)
  filter_upwards [h.smooth, he.eventuallyEq_nhds] with q hq hq'
  exact hq.congr_of_eventuallyEq hq'

theorem Centered.at_holomorphic (h : Centered x H) (hw : Working x H 𝔻₀)
    (ha : a ∈ 𝔻₀) (he : ∀ᶠ q : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (H q.1) q.2) :
    ∀ᶠ p in 𝓝 (x, a), ContDiffAt ℝ ∞ (Function.uncurry H) p := by
  obtain ⟨μ, d, hμ, h₀, hd, hs, hH⟩ := hw.data h.disk h.hol
  exact natural_near hμ h₀ hd hs hH
    ((continuousAt_id.prodMk continuousAt_const).eventually h.smooth)
    (mem_ball_zero_iff.mp ha) he

end WP.Analysis.PlanarRegularity.Beltrami

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCentered

/-! Recovery of a developing map at a variable point from a conformal disk germ. -/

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

theorem recover_shift (h : Centered x (shifted H J)) (hw : Working x (shifted H J) 𝔻₀)
    (ha : a ∈ 𝔻₀) (hr : 0 < r) {f : E → ℂ → ℂ}
    (hj : ∀ᶠ y in 𝓝 x, (∀ z ∉ T₀, J y z = z) ∧
      ∀ z ∈ ball a (r / 2), f y (J y z) = taper χ f y z)
    (hi : ∀ᶠ y in 𝓝 x, InjOn (f y) (ball a (r / 2)))
    (hc : ∀ᶠ t in 𝓝 a, χ t = 0) (h₀ : f x a = a)
    (hf : ∀ᶠ q in 𝓝 (x, a), ContDiffAt ℝ ∞ (Function.uncurry f) q)
    (he : ∀ᶠ q in 𝓝 (x, a), Post (shifted H J) (taper χ f) q) :
    ∀ᶠ q in 𝓝 (x, a), ContDiffAt ℝ ∞ (Function.uncurry H) q := by
  let G := shifted H J
  have ho : ∀ᶠ q : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (G q.1) q.2 := by
    filter_upwards [he, continuousAt_snd.eventually hc.eventually_nhds] with q hq hq'
    obtain ⟨B, hB, hB'⟩ := hq
    have h₁ : taper χ f q.1 =ᶠ[𝓝 q.2] id := by
      filter_upwards [hq'] with w hw
      simp [taper, hw]
    have h₂ : DifferentiableAt ℂ (taper χ f q.1) q.2 :=
      differentiableAt_id.congr_of_eventuallyEq h₁
    exact (hB.differentiableAt.comp q.2 h₂).congr_of_eventuallyEq hB'
  have hg := h.at_holomorphic hw ha ho
  let K := fun q : E × ℂ => (q.1, f q.1 q.2)
  have hK : Tendsto K (𝓝 (x, a)) (𝓝 (x, a)) := by
    have hKt : ContinuousAt K (x, a) := continuousAt_fst.prodMk hf.self_of_nhds.continuousAt
    simpa only [show K (x, a) = (x, a) from Prod.ext rfl h₀] using hKt.tendsto
  have hq : Function.uncurry H =ᶠ[𝓝 (x, a)] Function.uncurry G ∘ K := by
    filter_upwards [continuousAt_fst.eventually hj, continuousAt_snd.eventually
      (ball_mem_nhds a (half_pos hr)), hK.eventually (continuousAt_snd.eventually hc),
      hK.eventually (continuousAt_snd.eventually (ball_mem_nhds a (half_pos hr))),
      continuousAt_fst.eventually hi]
      with q hq hq' h₁ h₂ hi'
    have h₃ : J q.1 (f q.1 q.2) = q.2 := by
      have hh : f q.1 q.2 ∈ ball a (r / 2) := h₂
      apply hi' _ hq'
      · rw [hq.2 _ hh]; simp [taper, show χ (f q.1 q.2) = 0 from h₁]
      by_cases hv : f q.1 q.2 ∈ T₀
      · exact closedBall_subset_ball (by linarith : r / 4 < r / 2)
          ((support_invariant hq.1 _).mp hv)
      rwa [hq.1 _ hv]
    exact congrArg (H q.1) h₃.symm
  filter_upwards [hq.eventuallyEq_nhds, hf, hK.eventually hg] with q hq' hf' hg'
  exact (hg'.comp q (f := K) (contDiffAt_fst.prodMk hf')).congr_of_eventuallyEq hq'

end WP.Analysis.PlanarRegularity.Beltrami

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiMotion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathChain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathWork

/-! Pulling the local equation through conformal coordinates on both sides. -/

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

theorem working_patch (hS : MeasurableSet S) {c : ℂ} {r : ℝ} {G : ℂ → ℂ}
    (hg : ∀ z ∈ S, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hm : MapsTo G S (closedBall c r)) {Φ : E → C(↥(closedBall c r), ℂ)}
    (hΦ : AnalyticAt ℂ Φ x) {f : E → ℂ → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ∀ z, ∀ hz : z ∈ S,
      Φ x ⟨G z, hm hz⟩ = 0 ∧ ContDiffAt ℝ 1 (f y) (G z) ∧
        dbar (f y) (G z) = Φ y ⟨G z, hm hz⟩ * dz (f y) (G z) ∧
        ∃ B : ℂ → ℂ, AnalyticAt ℂ B (f y (G z)) ∧ H y =ᶠ[𝓝 z] B ∘ (f y ∘ G)) :
    Working x H S := by
  let d : C(↥S, ℂ) := ⟨fun z => deriv G z, continuous_iff_continuousAt.mpr fun z =>
    (hg _ z.property).1.deriv.continuousAt.comp continuousAt_subtype_val⟩
  let g : C(↥S, ↥(closedBall c r)) := ⟨fun z => ⟨G z,hm z.property⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z =>
      (hg _ z.property).1.continuousAt.comp continuousAt_subtype_val) _⟩
  let μ := pullCoefficient d g hS
  refine ⟨μ ∘ Φ,(μ.analyticAt _).comp hΦ,?_,?_⟩
  · apply Lp.ext
    filter_upwards [pull_ae d g hS (Φ x), Lp.coeFn_zero ℂ ⊤ volume] with z hz hz'
    rw [Function.comp_apply,show μ (Φ x) z = _ from hz,hz']
    unfold takePatch
    split
    · rename_i he
      rw [show Φ x (g ⟨z,he⟩) = 0 from (h.self_of_nhds z he).1,mul_zero]
      rfl
    · rfl
  filter_upwards [h] with y hy
  have hh (z) (hz : z ∈ S) : ContDiffAt ℝ 1 (H y) z ∧
      dbar (H y) z = takePatch d g (Φ y) z * dz (H y) z := by
    obtain ⟨_,hf,he,B,hB,h₀⟩ := hy z hz
    obtain ⟨ha,hd⟩ := hg z hz
    have hc : ContDiffAt ℝ 1 (f y ∘ G) z := hf.comp _ (ha.contDiffAt.restrict_scalars ℝ)
    refine ⟨((hB.contDiffAt.restrict_scalars ℝ).comp z hc).congr_of_eventuallyEq h₀,
      postcompose (hc.differentiableAt one_ne_zero) hB.differentiableAt h₀ ?_⟩
    rw [takePatch,dite_eq_left hz]
    exact transport_equation ha.differentiableAt hd (hf.differentiableAt one_ne_zero) he
  refine ⟨fun z hz => (hh z hz).1,?_⟩
  filter_upwards [pull_ae d g hS (Φ y)] with z hz
  rw [Function.comp_apply,show μ (Φ y) z = _ from hz]
  exact ⟨fun he => (hh z he).2,fun he => by rw [takePatch, dite_eq_right he]⟩

end WP.Analysis.PlanarRegularity.Beltrami

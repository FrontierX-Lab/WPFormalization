import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSmooth

/-! The choice of disk phase drops out of the hyperbolic density. -/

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

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem Working.factor (h : Working x H 𝔻₀)
    (hc : ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, H y w = (u w).val)
    (hd : ∀ᶠ q : E × ℂ in 𝓝 (x, (0 : ℂ)), DifferentiableAt ℂ (H q.1) q.2) :
    ContDiffAt ℝ ∞ (fun y => ‖deriv (H y) 0‖ ^ 2) x ∧
      ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (H y) 0 ∧ deriv (H y) 0 ≠ 0 := by
  obtain ⟨s,hs,hf⟩ := h.smooth hc hd
  have hm : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (H y) 0 ∧ deriv (H y) 0 ≠ 0 := by
    obtain ⟨U,hU,V,hV,h'⟩ := mem_nhds_prod_iff.mp hd
    filter_upwards [hU,hc] with y hy hy'
    obtain ⟨u,hu⟩ := hy'.2
    have ha : AnalyticAt ℂ (H y) 0 :=
      DifferentiableOn.analyticAt (fun z hz =>
        (h' (show (y,z) ∈ _ from ⟨hy,hz⟩)).differentiableWithinAt) hV
    exact ⟨ha, Uniformization.deriv_ne_zero_of_injOn ha (ball_mem_nhds _ one_pos)
      (homeo_at hu).2.2⟩
  let B := fun y z => s y * H y z
  have hb : ContDiffAt ℝ ∞ (Function.uncurry B) (x,0) := hf.self_of_nhds
  have ht : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (B y) 0) x :=
    hb.fderiv (f := B) (g := fun _ => 0) contDiffAt_const (by simp)
  have ha : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (B y) 0 1) x := ht.clm_apply contDiffAt_const
  refine ⟨(ha.norm_sq ℂ).congr_of_eventuallyEq ?_,hm⟩
  filter_upwards [hm,hs] with y hy hy'
  have he := hy.1.differentiableAt.hasDerivAt.const_mul (s y)
  have hn : fderiv ℝ (B y) 0 1 = s y * deriv (H y) 0 := by
    rw [show fderiv ℝ (B y) 0 = _ from (he.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact one_smul ℂ _
  rw [hn,norm_mul,hy',one_mul]

end WP.Analysis.PlanarRegularity.Beltrami

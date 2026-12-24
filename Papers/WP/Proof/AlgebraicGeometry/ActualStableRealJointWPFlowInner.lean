import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowAdjust

/-! Uniform injectivity of a parameterized displacement on the smaller disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


variable {a : ℂ} {r : ℝ} {χ : ℂ → ℂ} {J : E → ℂ ≃ₜ ℂ}
local notation "T₀" => adjustmentSupport a r
variable {f : E → ℂ → ℂ}

theorem inner_injective (hr : 0 < r)
    (hc : ∀ t ∈ closedBall a r, ContDiffAt ℝ 1 (Function.uncurry f) (x, t))
    (h₀ : ∀ t ∈ closedBall a r, f x t = t) :
    ∀ᶠ y in 𝓝 x, InjOn (f y) (ball a (r / 2)) := by
  let A : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ := fun z => (A z : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp A.contDiff
  let g := taper ψ f
  have hg (z) (hz : z ∈ closedBall a r) : ContDiffAt ℝ 1 (Function.uncurry g) (x, z) :=
    taper_smooth hψ (hc _ hz)
  have ht (z) (hz : z ∈ ball a (r / 2)) (y) : g y z = f y z := by
    have he : A z = 1 := A.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [g, taper, ψ, he]
  have hs (y z) (hz : z ∉ closedBall a r) : g y z = z := by
    have he : A z = 0 := A.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le
    simp [g, taper, ψ, he]
  have hg₀ (z) : g x z = z := by
    by_cases hz : z ∈ closedBall a r
    · simp [g, taper, h₀ z hz]
    exact hs _ _ hz
  obtain ⟨e, he⟩ := compact_homeomorphism g (isCompact_closedBall a r) hg hg₀ hs
  filter_upwards [he] with y hy s hs' t ht' hst
  apply (e y).injective
  rw [hy.1, hy.1, ht _ hs', ht _ ht', hst]

end WP.Analysis.PlanarRegularity.Beltrami

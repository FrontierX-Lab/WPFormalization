import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistantStars
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalConclusion

/-! A localized three-arm bound implies the original scalar law. The
constants need only be uniform within each fixed compact window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

theorem published_minimum_of_distantRate {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (h : distantRate μ) : PublishedBrownianMinimumDistanceLaw := by
  apply (published_minimum_iff_projected_le hφ hμ).mpr
  have hm := localMissed_bound_of_rate hφ hμ (starRate_of_distantRate h)
  exact (ae_projection_eq_of_local hφ hμ hm).mono fun _ he => he.le

theorem published_minimum_of_distant_stars
    (h : ∀ (ψ : ℕ → ℕ) (ν : ProbabilityMeasure Boltzmann.Triple), StrictMono ψ →
      Tendsto (fun n => planeTripleLaw (ψ n)) atTop (𝓝 ν) → distantRate ν) :
    PublishedBrownianMinimumDistanceLaw := by
  obtain ⟨ψ, ν, hψ, hν⟩ := exists_triple_limit
  exact published_minimum_of_distantRate hψ.tendsto_atTop hν (h ψ ν hψ hν)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

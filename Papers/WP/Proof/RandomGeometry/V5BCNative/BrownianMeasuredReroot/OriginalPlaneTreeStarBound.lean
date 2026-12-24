import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStarTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepConclusion

/-! The quantitative input is a one-code event with one fresh mass
sample. It suffices at the actual subsequential limit of the finite trees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison
variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem published_minimum_of_starMass (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, starMass μ (2 ^ j) ≤ K * (2 * c) ^ j) :
    PublishedBrownianMinimumDistanceLaw := by
  apply (published_minimum_iff_projected_le hφ hμ).mpr
  have hm : ∀ᶠ j : ℕ in atTop, missedMass (observedLaw μ) (2 ^ j) ≤ K * (2 * c) ^ j :=
    h.mono fun j hj => (missedMass_le_starMass hφ hμ (2 ^ j)).trans hj
  exact (ae_projection_eq_of_geometric hφ hμ hc hc' hm).mono fun _ he => he.le

theorem published_minimum_of_star_bound
    (h : ∀ (ψ : ℕ → ℕ) (ν : ProbabilityMeasure Boltzmann.Triple), StrictMono ψ →
      Tendsto (fun n => planeTripleLaw (ψ n)) atTop (𝓝 ν) →
      ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ᶠ j : ℕ in atTop, starMass ν (2 ^ j) ≤ K * (2 * c) ^ j) :
    PublishedBrownianMinimumDistanceLaw := by
  obtain ⟨ψ, ν, hψ, hν⟩ := exists_triple_limit
  obtain ⟨K, c, hc, hc', h'⟩ := h ψ ν hψ hν
  exact published_minimum_of_starMass hψ.tendsto_atTop hν hc hc' h'

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

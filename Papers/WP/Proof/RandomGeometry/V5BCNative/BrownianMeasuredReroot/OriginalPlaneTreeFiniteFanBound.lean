import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFanApproximation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOpenTransfer
import Batteries.Tactic.OpenPrivate

/-! The remaining quantitative bound is expressed entirely as a count
of original finite labelled trees, signs and ordered uniform marks. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison
open private ae_nonzero from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointIsometry

def fanTest (A : ℝ) (k j i : ℕ) : Test := fun l n x => finiteFan n x A k j i l

def fanCount (A : ℝ) (k j i l n : ℕ) : ℕ := Nat.card {x : Input n // finiteFan n x A k j i l}

theorem distantStar_le_count {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {A c : ℝ} {k j i : ℕ} (hc : 0 ≤ c)
    (h : ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (fanCount A k j i l n : ℝ) / Nat.card (Input n) ≤ c) :
    (observedLaw μ).real (distantStar A k j i) ≤ c := by
  refine transfer_observations (P := fanTest A k j i) hφ hμ hc ?_ ?_
  · simpa only [empirical_eq_card, fanTest, fanCount] using! h
  have ha : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
  filter_upwards [ae_nonzero μ, ha.quasiMeasurePreserving.ae (ae_metricBounds hφ hμ),
    ha.quasiMeasurePreserving.ae (ae_label_le hφ hμ)] with p hp hq hl hs
  filter_upwards [eventual_fan hq hl hs] with l he m x hm hx
  filter_upwards [eventual_approximation hm hx hp _ (tolerance_pos l)] with r hr
  exact he _ _ _ _ _ hr

theorem published_minimum_of_fan_counts
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
      ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ c < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ i < 2 ^ j,
        ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
          (fanCount A k j i l n : ℝ) / Nat.card (Input n) ≤ K * c ^ j) :
    PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_distant_stars
  intro ψ ν hψ hν A hA k hk
  obtain ⟨K, c, hK, hc, hc', h₀⟩ := h A hA k hk
  refine ⟨K, c, hc, hc', ?_⟩
  filter_upwards [h₀] with j hj
  have hh (i : ℕ) (hi : i < 2 ^ j) :=
    distantStar_le_count hψ.tendsto_atTop hν (by positivity) (hj i hi)
  refine (Finset.sum_le_sum (s := Finset.range (2 ^ j)) (fun i hi =>
    hh i (Finset.mem_range.mp hi))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
  push_cast
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

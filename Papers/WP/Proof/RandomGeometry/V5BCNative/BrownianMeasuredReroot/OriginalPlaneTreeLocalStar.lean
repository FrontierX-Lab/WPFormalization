import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStarTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalMissed

/-! Restrict to radii in a fixed compact interval and to a fixed
positive proportion away from the endpoints of the central geodesic. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison
variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

def localStar (A : ℝ) (k j i : ℕ) : Set Observation :=
  {q | A⁻¹ ≤ depth q.1.1.2 ∧ depth q.1.1.2 ≤ A ∧
    2 ^ (j - k) ≤ i ∧ i + 2 ^ (j - k) < 2 ^ j ∧ q ∈ star (2 ^ j) i}

theorem localMissed_le_star (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) (A : ℝ) (k j i : ℕ) :
    observedLaw μ (localizedMissed A k j i) ≤ observedLaw μ (localStar A k j i) := by
  obtain ⟨ν, ha, hb, hν⟩ := exists_radial_repointing hφ hμ
  have h₁ : ν.toMeasure.map Prod.fst = observedLaw μ :=
    congrArg ProbabilityMeasure.toMeasure ha
  have h₂ : ν.toMeasure.map Prod.snd = observedLaw μ :=
    congrArg ProbabilityMeasure.toMeasure hb
  rw [← h₁, outer_map_apply _ continuous_fst, ← h₂.trans h₁.symm,
    outer_map_apply _ continuous_snd]
  apply measure_mono_ae
  filter_upwards [hν] with w hw hm
  obtain ⟨hp, hq, G, hG, _⟩ := hw
  obtain ⟨hl, hu, hi, hi', hm⟩ := hm
  exact ⟨hl.trans_eq (hG.depth_eq hp).symm, (hG.depth_eq hp).trans_le hu, hi, hi',
    star_of_missed hG hp hq ((Nat.le_add_right _ _).trans_lt hi') hm⟩

def starRate (μ : ProbabilityMeasure Boltzmann.Triple) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ᶠ j : ℕ in atTop, (∑ i ∈ Finset.range (2 ^ j), (observedLaw μ).real
      (localStar A k j i)) ≤ K * (2 * c) ^ j

theorem starRate_of_uniform (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
    ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ i < 2 ^ j,
      (observedLaw μ).real (localStar A k j i) ≤ K * c ^ j) :
    starRate μ := by
  intro A hA k hk
  obtain ⟨K, c, hc, hc', h₀⟩ := h A hA k hk
  refine ⟨K, c, hc, hc', ?_⟩
  filter_upwards [h₀] with j hj
  refine (Finset.sum_le_sum (s := Finset.range (2 ^ j)) (fun i hi =>
    hj i (Finset.mem_range.mp hi))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
  push_cast
  ring

theorem localMissed_bound_of_rate (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) (h : starRate μ) :
    ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ᶠ j : ℕ in atTop, (∑ i ∈ Finset.range (2 ^ j), (observedLaw μ).real
        (localizedMissed A k j i)) ≤ K * (2 * c) ^ j := by
  intro A hA k hk
  obtain ⟨K, c, hc, hc', h₀⟩ := h A hA k hk
  refine ⟨K, c, hc, hc', ?_⟩
  filter_upwards [h₀] with j hj
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hj
  exact ENNReal.toReal_mono (measure_ne_top _ _) (localMissed_le_star hφ hμ A k j i)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

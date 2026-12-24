import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRayTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowMass

/-! A single critical size window estimate suffices. The weighted selection
retains the estimates after passage to a weakly convergent subsequence. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann

def awayRate (μ : ProbabilityMeasure Boltzmann.Triple) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ᶠ j : ℕ in atTop, (∑ i ∈ Finset.range (2 ^ j), (observedLaw μ).real
      (awayRay A k j i)) ≤ K * (2 * c) ^ j

theorem canonicalRate_of_awayRate {μ : ProbabilityMeasure Boltzmann.Triple}
    (h : awayRate μ) : canonicalRate μ := by
  intro A hA k hk
  obtain ⟨K, c, hc, hc', h₀⟩ := h A hA k hk
  let d := max c (3 / 4)
  have hd : 3 / 4 ≤ d := le_max_right _ _
  have hd₀ : 0 ≤ d := hc.trans (le_max_left _ _)
  refine ⟨max K 0 + 3, d, hd₀, max_lt hc' (by norm_num), ?_⟩
  filter_upwards [h₀] with j hj
  let ν := observedLaw μ
  let n : ℕ := 2 ^ j
  let L : ℝ := (3 / 2) ^ j
  have he (i : ℕ) : ν.real (canonicalMiss A k j i) ≤
      ν.real (awayRay A k j i) + ν.real (nearLevel n i L) := by
    have hs : canonicalMiss A k j i ⊆ awayRay A k j i ∪ nearLevel n i L := by
      intro w hw
      by_cases hm : w ∈ nearLevel n i L
      · exact Or.inr hm
      exact Or.inl ⟨hw, hm⟩
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib, add_mul]
  apply add_le_add
  · exact hj.trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (le_max_left _ _) (by norm_num)) _) (by positivity) (le_max_right _ _))
  · have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
    have hL' : L ≤ (2 * d) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith only [hd]) _
    exact (nearLevel_mass ν n (zero_le_one.trans hL)).trans (by linarith only [hL, hL'])


def rayProbability (m A k j : ℕ) : ℝ :=
  raySum (A : ℝ) k j (m - 1) / (2 : ℝ) ^ j

theorem rayProbability_nonneg (m A k j : ℕ) : 0 ≤ rayProbability m A k j :=
  div_nonneg (Finset.sum_nonneg fun _ _ => rayFraction_nonneg _ _ _ _ _) (by positivity)

theorem published_minimum_of_ray_windows
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        ∑ m ∈ window N, sizeMass m * rayProbability m A k j ≤ K * r ^ j / (N : ℝ) ^ 2) :
    PublishedBrownianMinimumDistanceLaw := by
  obtain ⟨φ, hφ, hr⟩ := weighted_window_select
    (fun m A k => rayProbability m (A + 1) (k + 1))
    (fun _ _ _ _ => rayProbability_nonneg _ _ _ _)
    (fun A k => h (A + 1) (by omega) (k + 1) (by omega))
  have htop : Tendsto (fun n => φ n - 1) atTop atTop :=
    tendsto_atTop.2 fun k => (hφ.eventually (eventually_ge_atTop (k + 1))).mono fun n hn =>
      Nat.le_sub_of_add_le hn
  have ht : IsCompact (closure (range planeTripleLaw)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply planeTriple_tight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self _
  obtain ⟨μ, _, ψ, hψ, hμ⟩ := ht.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := planeTripleLaw) (φ n - 1)))
  apply published_minimum_of_canonicalRate (htop.comp hψ.tendsto_atTop) hμ
  apply canonicalRate_of_awayRate
  intro A hA k hk
  obtain ⟨K, r, h₀, h₁, hrate⟩ := hr (A - 1) (k - 1)
  rw [Nat.sub_add_cancel hA, Nat.sub_add_cancel hk] at hrate
  refine ⟨K, r, h₀, h₁, ?_⟩
  filter_upwards [hrate] with j hj
  apply raySum_transfer (htop.comp hψ.tendsto_atTop) hμ
  filter_upwards [hψ.tendsto_atTop.eventually hj] with n hn
  have hd := (div_le_iff₀ (show 0 < (2 : ℝ) ^ j by positivity)).mp hn
  refine hd.trans_eq ?_
  rw [mul_pow]
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalLayer

/-! Remove the localization. Rates may deteriorate arbitrarily as the
coarse scale decreases or the distance range grows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_projection_eq_of_local (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ᶠ j : ℕ in atTop, (∑ i ∈ Finset.range (2 ^ j), (observedLaw μ).real
        (localizedMissed (A : ℝ) k j i)) ≤ K * (2 * c) ^ j) :
    ∀ᵐ ω : Observed ∂observedLaw μ,
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) = ω.1.2 ((0 : I), ω.2) := by
  have hall : ∀ᵐ ω : Observed ∂observedLaw μ, ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
      let d := ω.1.2 ((0 : I), ω.2)
      (A : ℝ)⁻¹ ≤ d → d ≤ A → 0 < d → ∀ R : ℝ,
      (∀ x y : I, ω.1.2 (x, y) ≤ d / 2 ^ k → dist (proj ω.1 x) (proj ω.1 y) ≤ R) →
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) ≤ d + 2 * R := by
    refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun hA =>
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
    obtain ⟨K, c, hc, hc', hrate⟩ := h A hA k hk
    exact ae_layer hφ hμ hk hc hc' hrate
  filter_upwards [hall,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_mesh_projection hφ hμ (show (1 : ℝ) / 2 < 3 / 4 by norm_num)),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_triple_geometry hφ hμ),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_projection_zero hφ hμ),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_geodesic_mesh hφ hμ)] with ω hω hmod hg hz hm
  apply le_antisymm _ (hg.2.1 0 ω.2)
  let d := ω.1.2 ((0 : I), ω.2)
  change dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) ≤ d
  by_cases hd : 0 < d
  · obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (max d d⁻¹))
    obtain ⟨hA, h₁, h₂⟩ := (max_lt_iff.mp hA).imp_right max_lt_iff.mp
    have hA' : 1 ≤ A := by exact_mod_cast hA.le
    have h₀ : (A : ℝ)⁻¹ ≤ d := by
      rw [← inv_le_inv₀ hd (by positivity), inv_inv]
      exact h₂.le
    obtain ⟨C, _, hC⟩ := hmod d
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
    have ht' := (tendsto_const_nhds (x := d)).add ((ht.const_mul C).const_mul 2)
    rw [mul_zero, mul_zero, add_zero] at ht'
    apply ge_of_tendsto ht'
    filter_upwards [hC, eventually_ge_atTop 1] with k hk hk'
    exact hω A hA' k hk' h₀ h₁.le hd _ hk
  · rw [(hz _ _).mp (le_of_not_gt hd), dist_self]
    obtain ⟨_, a, _, _, ha, he, _⟩ := hm 0 ω.2 0
    exact le_trans (mul_nonneg (show (0 : ℝ) ≤ ((0 : ℕ) : ℝ) + 1 by norm_num) ha) he.le

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalCost

/-! Remove the two localizations on the endpoints. The integer excess
bound for the interior comparisons may depend on both mesh sizes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann

def verticalRate (φ : ℕ → ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
    ∃ T τ K c : ℝ, 0 < τ ∧ τ < 2 ∧ 0 ≤ K ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ᶠ j : ℕ in atTop, ∃ B : ℕ, ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      empirical (φ n) {x | verticalFailure A k j B (T * τ ^ j) l (φ n) x} ≤ K * c ^ j

set_option maxHeartbeats 420000 in
-- The observation law appears both as a product measure and as a probability measure.
theorem published_minimum_of_verticalRate {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (h : verticalRate φ) : PublishedBrownianMinimumDistanceLaw := by
  have hall : ∀ᵐ p : Observation ∂observedLaw μ, ∀ A : ℕ, 1 ≤ A → (A : ℝ)⁻¹ < readRoot p →
      readRoot p < (A : ℝ) → projectedRoot p ≤ readRoot p := by
    refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun hA => ?_
    have ha : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have he : ∀ᵐ p : Observation ∂observedLaw μ, ∀ k : ℕ, 1 ≤ k →
        (A : ℝ)⁻¹ < readRoot p → readRoot p < (A : ℝ) → limited p A k ((3 / 4) ^ k) →
        projectedRoot p ≤ readRoot p + 2 * (3 / 4) ^ k := by
      refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
      obtain ⟨T, τ, K, c, hτ, hτ', hK, hc, hc', ht⟩ := h A hA k hk
      exact ae_vertical_layer hφ hμ ha hτ hτ' hK hc hc' ht
    filter_upwards [he, ae_limited hφ hμ A (show (1 : ℝ) / 2 < 3 / 4 by norm_num)]
      with p hp hl hd hd'
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
    have ht' := (tendsto_const_nhds (x := readRoot p)).add (ht.const_mul 2)
    rw [mul_zero, add_zero] at ht'
    apply ge_of_tendsto ht'
    filter_upwards [hl, eventually_ge_atTop 1] with k hk hk'
    exact hp k hk' hd hd' hk
  apply (published_minimum_iff_projected_le hφ hμ).mpr
  have ha : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
  change ∀ᵐ p : Observation ∂observedLaw μ, projectedRoot p ≤ readRoot p
  filter_upwards [hall, ha.quasiMeasurePreserving.ae (ae_projection_zero hφ hμ),
    ha.quasiMeasurePreserving.ae (ae_metricBounds hφ hμ)] with p hp hz hd
  let d := readRoot p
  by_cases h₀ : 0 < d
  · obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (max d d⁻¹))
    obtain ⟨ha, h₁, h₂⟩ := (max_lt_iff.mp hA).imp_right max_lt_iff.mp
    have hA' : 1 ≤ A := by exact_mod_cast ha.le
    refine hp A hA' ?_ h₁
    rw [← inv_lt_inv₀ h₀ (by positivity), inv_inv]
    exact h₂
  · change dist (proj p.1 0) (proj p.1 p.2) ≤ _
    change ∀ s t : I, p.1.2 (s, t) ≤ 0 ↔ proj p.1 s = proj p.1 t at hz
    rw [(hz 0 p.2).mp (le_of_not_gt h₀), dist_self]
    exact hd.1 _ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCanonicalLayer
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientScalar

/-! Remove the joint coupling and endpoint cutoffs. A rate for contacts
with one fixed first descent ray suffices for the minimum distance law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

def canonicalRate (μ : ProbabilityMeasure Boltzmann.Triple) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ j : ℕ in atTop,
    canonicalMass (observedLaw μ) A k j ≤ K * (2 * c) ^ j

private theorem upper_of_layers (w : Observation × Observation)
    (hw : Paired w) (hc : ChordBounds w.1)
    (hall : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → LayerBound w A k)
    (hmod : ∀ d : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ s t : I,
      w.1.1.2 (s, t) ≤ d / 2 ^ j →
      dist (proj w.1.1 s) (proj w.1.1 t) ≤ C * (3 / 4) ^ j) :
    projectedRoot w.1 ≤ readRoot w.1 := by
  obtain ⟨hp, _, G, hG, _⟩ := hw
  let d := depth w.2.1.1.2
  change dist (proj w.1.1 0) (proj w.1.1 w.1.2) ≤ w.1.1.2 (0, w.1.2)
  rw [← hG.depth_eq hp]
  by_cases hd : 0 < d
  · obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (max d d⁻¹))
    obtain ⟨hA, h₁, h₂⟩ := (max_lt_iff.mp hA).imp_right max_lt_iff.mp
    have hA' : 1 ≤ A := by exact_mod_cast hA.le
    have h₀ : (A : ℝ)⁻¹ ≤ d := by
      rw [← inv_le_inv₀ hd (by positivity), inv_inv]
      exact h₂.le
    obtain ⟨C, hC, hmesh⟩ := hmod d
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
    have ht' := (tendsto_const_nhds (x := d)).add ((ht.const_mul C).const_mul 8)
    rw [mul_zero, mul_zero, add_zero] at ht'
    apply ge_of_tendsto ht'
    filter_upwards [hmesh, eventually_ge_atTop 1] with k hk hk'
    exact hall A hA' k hk' h₀ h₁.le hd _ (by positivity) hk
  have he : w.1.1.2 (0, w.1.2) ≤ 0 := (hG.depth_eq hp).ge.trans (le_of_not_gt hd)
  rw [(hc.2.2.2 _ _).mp he, dist_self, hG.depth_eq hp]
  exact hp.1 _ _

theorem published_minimum_of_canonicalRate {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (h : canonicalRate μ) : PublishedBrownianMinimumDistanceLaw := by
  apply (published_minimum_iff_projected_le hφ hμ).mpr
  obtain ⟨ν, ha, hb, hν⟩ := exists_radial_repointing hφ hμ
  have hf : MeasurePreserving Prod.fst ν.toMeasure (observedLaw μ) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure ha⟩
  have hs : MeasurePreserving Prod.snd ν.toMeasure (observedLaw μ) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hb⟩
  have hall : ∀ᵐ w ∂ν.toMeasure, ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → LayerBound w A k := by
    refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun hA =>
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
    obtain ⟨K, c, hc, hc', hrate⟩ := h A hA k hk
    exact ae_chord_layer hφ hμ hf hs hν hk hc hc' hrate
  have hm : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
  change ∀ᵐ p ∂observedLaw μ, projectedRoot p ≤ readRoot p
  rw [← hf.map_eq, ae_map_iff measurable_fst.aemeasurable
    (measurableSet_le measurable_projectedRoot continuous_readRoot.measurable)]
  filter_upwards [hall, hν, hf.quasiMeasurePreserving.ae (ae_chord_bounds hφ hμ),
    hf.quasiMeasurePreserving.ae (hm.quasiMeasurePreserving.ae
      (ae_mesh_projection hφ hμ (show (1 : ℝ) / 2 < 3 / 4 by norm_num)))] with w hw hp hc hm'
  exact upper_of_layers w hp hc hw hm'

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

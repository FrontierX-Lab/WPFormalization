import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients
import Papers.WP.Proof.HigherOrder.CanonicalSymmetryFromRemainder
import Papers.WP.Proof.HigherOrder.RecursiveRemainderProof

/-! A sharp remainder immediately bounds the next canonical coefficient.
The established coarse expansion is used only to identify the limit. -/

noncomputable section
namespace WP.HigherOrder
open Filter Set Finset
open scoped Topology

/-- No separate coefficient assumption is needed once the actual lower
order profile remainder is available in the sharp norm. -/
theorem profile_coefficient_bound_of_eventual_remainder (P : PsiTheory)
    (d : List ℕ) (hd : 1 ≤ d.length) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) (j : ℕ) (C : ℝ)
    (hBound : ∀ᶠ g : ℕ in atTop,
      |profile P g d Y-truncationValue (formalProfile P Y d) j
        (1/(complexity g d.length:ℝ))| ≤ C/(complexity g d.length:ℝ)^j) :
    |profileCoefficient P Y d j| ≤ C := by
  let h (g : ℕ) : ℝ := complexity g d.length
  have hAt : Tendsto h atTop atTop := Analysis.complexity_real_tendsto_atTop _
  have hKnown := profile_has_canonical_expansion_of_recursiveRemainder P
    (canonical_uniform_recursive_remainders P) d hd Y hY
  have hConv := inverse_expansion_coefficient_tendsto (fun g => profile P g d Y) h
    (profileCoefficient P Y d) hAt hKnown j
  apply le_of_tendsto hConv.abs
  filter_upwards [hBound, hAt.eventually (eventually_gt_atTop (0:ℝ))] with g hg hg0
  change 0 < h g at hg0
  have he : truncationValue (formalProfile P Y d) j (1/h g) =
      ∑ i ∈ range j, profileCoefficient P Y d i/(h g)^i := by
    simp only [truncationValue_at_inverse, formalProfile, PowerSeries.coeff_mk]
  change |profile P g d Y-truncationValue (formalProfile P Y d) j (1/h g)| ≤ C/(h g)^j at hg
  simp only [he,abs_mul,abs_of_pos (pow_pos hg0 _)] at hg ⊢
  exact (mul_le_mul_of_nonneg_left hg (pow_nonneg hg0.le j)).trans_eq
    (by field_simp [hg0.ne'])

end WP.HigherOrder

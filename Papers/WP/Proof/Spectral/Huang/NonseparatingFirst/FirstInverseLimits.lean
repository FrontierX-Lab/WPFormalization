import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace WP.V5.Spectral.NonseparatingFirstProof
open Filter
open scoped Topology

/-- The literal first recursive residual, valid for arbitrary sequences. -/
lemma inverse_limit_coefficient_one (f scale:ℕ→ℝ) :
    WP.HigherOrder.inverseLimitCoefficient f scale 1=
      limUnder atTop (fun i=>scale i*(f i-
        WP.HigherOrder.inverseLimitCoefficient f scale 0)) := by
  rw [WP.HigherOrder.inverseLimitCoefficient_eq]
  simp only [Fin.sum_univ_one,Fin.val_zero,pow_zero,div_one,pow_one]

/-- A first residual limit recovers the zero coefficient before identifying
its first coefficient. No expansion or chosen coefficient family is assumed. -/
lemma inverse_limits_zero_one_of_first_residual (f scale:ℕ→ℝ)(a₀ a₁:ℝ)
    (hs:Tendsto scale atTop atTop)
    (hf:Tendsto (fun i=>scale i*(f i-a₀)) atTop (𝓝 a₁)) :
    WP.HigherOrder.inverseLimitCoefficient f scale 0=a₀ ∧
    WP.HigherOrder.inverseLimitCoefficient f scale 1=a₁ := by
  have hz:Tendsto (fun i=>f i-a₀) atTop (𝓝 0) := by
    apply (hf.div_atTop hs).congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with i hi
    field_simp [ne_of_gt hi]
  have ht:Tendsto f atTop (𝓝 a₀) := by
    have h := hz.add_const a₀
    simpa only [sub_add_cancel,zero_add] using h
  have hc:WP.HigherOrder.inverseLimitCoefficient f scale 0=a₀ := by
    rw [WP.HigherOrder.inverseLimitCoefficient_eq]
    simp only [pow_zero,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,one_mul]
    exact ht.limUnder_eq
  refine ⟨hc,?_⟩
  rw [inverse_limit_coefficient_one,hc]
  exact hf.limUnder_eq

end WP.V5.Spectral.NonseparatingFirstProof

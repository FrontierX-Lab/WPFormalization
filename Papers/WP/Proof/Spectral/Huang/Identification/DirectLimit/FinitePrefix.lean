import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients
import Papers.WP.Proof.Spectral.Huang.Identification.FinitePrefixUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.DirectLimitIdentification
open Filter Finset
open scoped _root_.Topology

theorem coefficient_tendsto_of_one_remainder (f scale a : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop) (k : ℕ)
    (hrem : ∃ C : ℝ,0<C ∧ ∃ G : ℕ,∀ i≥G,0<scale i ∧
      |f i-∑j∈range (k+1),a j/(scale i)^j|≤C/(scale i)^(k+1)) :
    Tendsto (fun i => (scale i)^k *
      (f i - ∑ j ∈ range k, a j / (scale i)^j)) atTop (𝓝 (a k)) := by
  obtain ⟨C,hC,G,hG⟩ := hrem
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Gs,hGs⟩ := eventually_atTop.mp (hscale.eventually (eventually_gt_atTop (C/ε)))
  refine ⟨max G Gs,?_⟩
  intro i hi
  have hgi : G ≤ i := (le_max_left _ _).trans hi
  have hgsi : Gs ≤ i := (le_max_right _ _).trans hi
  obtain ⟨hs,hb⟩ := hG i hgi
  have hid : (scale i)^k * (f i-∑j∈range k,a j/(scale i)^j)-a k =
      (scale i)^k * (f i-∑j∈range (k+1),a j/(scale i)^j) := by
    rw [sum_range_succ]
    field_simp [hs.ne']
    ring
  have hm : |(scale i)^k * (f i-∑j∈range k,a j/(scale i)^j)-a k| ≤ C/scale i := by
    rw [hid,abs_mul,abs_of_pos (pow_pos hs k)]
    calc
      _ ≤ (scale i)^k*(C/(scale i)^(k+1)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le _)
      _ = C/scale i := by rw [pow_succ]; field_simp [hs.ne']
  rw [Real.dist_eq]
  apply hm.trans_lt
  apply (div_lt_iff₀ hs).mpr
  have hh := (div_lt_iff₀ hε).mp (hGs i hgsi)
  linarith

/-- The literal recursive inverse limits equal every coefficient in a
single genuine finite prefix. No expansion at larger orders is assumed. -/
theorem inverseLimitCoefficient_eq_of_finite_remainder (f scale a : ℕ→ℝ) (R : ℕ)
    (hscale : Tendsto scale atTop atTop)
    (hrem : ∃ C : ℝ,0<C ∧ ∃ G : ℕ,∀ i≥G,0<scale i ∧
      |f i-∑j∈range (R+1),a j/(scale i)^j|≤C/(scale i)^(R+1)) :
    ∀ k≤R, WP.HigherOrder.inverseLimitCoefficient f scale k=a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [WP.HigherOrder.inverseLimitCoefficient_eq]
    have hs (i : ℕ) :
        (∑j:Fin k,WP.HigherOrder.inverseLimitCoefficient f scale j/(scale i)^(j:ℕ)) =
          ∑j∈range k,a j/(scale i)^j := by
      calc
        _ = ∑j:Fin k,a j/(scale i)^(j:ℕ) := by
          apply sum_congr rfl
          intro j hj
          rw [ih j j.isLt (by omega)]
        _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ=>a j/(scale i)^j) k
    simp_rw [hs]
    exact (coefficient_tendsto_of_one_remainder f scale a hscale k
      (CoefficientIdentification.finite_prefix_remainder_restrict f scale a R hscale hrem k hk)).limUnder_eq

end WP.V5.Spectral.DirectLimitIdentification

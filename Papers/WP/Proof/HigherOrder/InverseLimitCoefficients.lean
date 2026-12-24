import Papers.WP.Proof.HigherOrder.AsymptoticUniqueness

noncomputable section
namespace WP.HigherOrder
open Filter Finset
open scoped Topology

/-- Coefficients are defined from the given sequence itself. Existence of the
successive limits is a theorem, not a field or a premise of this definition. -/
def inverseLimitCoefficient (f scale : ℕ → ℝ) : ℕ → ℝ :=
  Nat.strongRec fun k prev =>
    limUnder atTop (fun i => (scale i)^k *
      (f i - ∑ j : Fin k, prev j j.isLt / (scale i)^(j:ℕ)))

lemma inverseLimitCoefficient_eq (f scale : ℕ → ℝ) (k : ℕ) :
    inverseLimitCoefficient f scale k = limUnder atTop (fun i => (scale i)^k *
      (f i - ∑ j : Fin k, inverseLimitCoefficient f scale j / (scale i)^(j:ℕ))) := by
  unfold inverseLimitCoefficient
  rw [Nat.strongRec_eq]

/-- A genuine remainder bound gives convergence of the actual kth residual. -/
theorem inverse_expansion_coefficient_tendsto (f scale a : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop) (ha : HasInversePowerExpansion f scale a)
    (k : ℕ) :
    Tendsto (fun i => (scale i)^k *
      (f i - ∑ j ∈ range k, a j / (scale i)^j)) atTop (𝓝 (a k)) := by
  obtain ⟨C,hC,G,hG⟩ := ha k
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

/-- The literal recursive limits identify every coefficient of any genuine
inverse-power expansion. No expansion is assumed for the limit-defined family. -/
theorem inverseLimitCoefficient_eq_of_expansion (f scale a : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop) (ha : HasInversePowerExpansion f scale a) :
    inverseLimitCoefficient f scale = a := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [inverseLimitCoefficient_eq]
    have hs (i : ℕ) :
        (∑j:Fin k,inverseLimitCoefficient f scale j/(scale i)^(j:ℕ)) =
          ∑j∈range k,a j/(scale i)^j := by
      calc
        _ = ∑j:Fin k,a j/(scale i)^(j:ℕ) := by
          apply sum_congr rfl
          intro j hj
          rw [ih j j.isLt]
        _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => a j/(scale i)^j) k
    simp_rw [hs]
    exact (inverse_expansion_coefficient_tendsto f scale a hscale ha k).limUnder_eq

end WP.HigherOrder

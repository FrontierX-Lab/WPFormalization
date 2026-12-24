import Papers.WP.Proof.Coefficients.V5StableGenusGamma.Allocations

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableGenusGamma
open Finset WP.TightSeparating
open scoped BigOperators

def genusGammaSum (w N : ℕ) (p : Fin w → ℕ) : ℝ :=
  ∑ a ∈ stableGenusAllocations w N p, ∏ i, gammaWeight (complexity (a i) (p i))

lemma encoded_gamma_product (w N : ℕ) (p : Fin w → ℕ) (a : Fin w → Fin (N+1))
    (ha : a ∈ stableGenusAllocations w N p) :
    (∏ j ∈ range w, gammaWeight (encodeVector w (allocationDeficits w N p a) j + 1)) =
      ∏ i, gammaWeight (complexity (a i) (p i)) := by
  rw [encodeVector_prod w (allocationDeficits w N p a) (fun j => gammaWeight (j+1))]
  apply prod_congr rfl
  intro i _
  have hs := ((mem_stableGenusAllocations w N p a).mp ha).2 i
  congr 1
  unfold allocationDeficits Stable complexity at *
  omega

/-- Actual ordered genus allocations inject into the canonical positive
complexity convolution. Dropping parity and genus restrictions only adds
positive terms; no desired Gamma inequality is an input. -/
theorem genusGammaSum_le_allocation (w N : ℕ) (p : Fin w → ℕ) :
    genusGammaSum w N p ≤ gammaAllocation w (totalComplexity w N p - w) := by
  unfold genusGammaSum gammaAllocation
  apply sum_le_sum_of_injOn (fun a => encodeVector w (allocationDeficits w N p a))
    (allocation_encoding_injective w N p)
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact encodeVector_mem_antidiagonal w _ _ (allocation_deficit_sum w N p a ha)
  · intro a ha
    rw [encoded_gamma_product w N p a ha]
  · intro q _hq _hnot
    exact prod_nonneg (fun j _ => (gammaWeight_pos (q j+1) (by omega)).le)

/-- Exact factorial/Gamma convolution bound for the computed source genus
sum, preserving the full square-root factor. Includes impossible/empty data. -/
theorem actual_genus_gamma_sqrt_bound (w N : ℕ) (p : Fin w → ℕ) :
    Real.sqrt (totalComplexity w N p : ℝ) * genusGammaSum w N p ≤
      Real.sqrt (w : ℝ) * (3 : ℝ)^w * ((totalComplexity w N p - w).factorial : ℝ) := by
  by_cases hw : w ≤ totalComplexity w N p
  · have h := gamma_allocation_sqrt_bound w (totalComplexity w N p - w)
    rw [Nat.sub_add_cancel hw] at h
    exact (mul_le_mul_of_nonneg_left (genusGammaSum_le_allocation w N p)
      (Real.sqrt_nonneg _)).trans h
  · have he : stableGenusAllocations w N p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hw (allocation_total_ge_card w N p a ha)
    simp only [genusGammaSum,he,sum_empty,mul_zero]
    positivity

/-- Ratio at the identical total complexity, with the original exact
factorial deficit retained. -/
theorem actual_genus_gamma_ratio (w N : ℕ) (p : Fin w → ℕ)
    (hw : 1 ≤ w) (hH : w ≤ totalComplexity w N p) :
    genusGammaSum w N p / gammaWeight (totalComplexity w N p) ≤
      (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
        (((totalComplexity w N p - w).factorial : ℝ) /
          ((totalComplexity w N p - 1).factorial : ℝ)) := by
  have hpos := gammaWeight_pos (totalComplexity w N p) (hw.trans hH)
  have h := gamma_allocation_ratio_bound w (totalComplexity w N p - w) hw
  rw [Nat.sub_add_cancel hH] at h
  exact (div_le_div_of_nonneg_right (genusGammaSum_le_allocation w N p) hpos.le).trans h

end WP.V5.Stage1.StableGenusGamma

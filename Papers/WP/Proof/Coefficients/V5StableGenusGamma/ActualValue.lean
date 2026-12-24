import Papers.WP.Proof.Coefficients.V5StableGenusGamma.ComponentFactors
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableGenusGamma
open Set Finset WP.TightSeparating WP.V5.Stage1.StableEnvelope
open scoped BigOperators

/-- The actual source exterior numerator restricted to stable vertices,
summing every admissible ordered genus allocation. -/
def stableGenusValue (P : PsiTheory) (w N : ℕ) (p : Fin w → ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ stableGenusAllocations w N p, ∏ i, markedF P (a i) (p i) x

/-- A uniform bound for the original Phi genus sum, retaining every common
4, Z and r factor. The same C is chosen before w,N,p and the full x interval. -/
theorem actual_stable_genus_envelope (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w N : ℕ) (p : Fin w → ℕ), (∀ i, 1 ≤ p i) →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      0 ≤ stableGenusValue P w N p x ∧
      stableGenusValue P w N p x ≤
        C^w * (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
          Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2) * genusGammaSum w N p := by
  obtain ⟨C,hC,hbound⟩ := all_positive_marking_component_envelope P
  refine ⟨C,hC,?_⟩
  intro w N p hp x hx
  have hY := (inverseY_branch x hx).1
  have heY := (inverseY_branch x hx).2
  have hnon (a : Fin w → Fin (N+1)) (ha : a ∈ stableGenusAllocations w N p) :
      0 ≤ ∏ i, markedF P (a i) (p i) x := by
    exact prod_nonneg (fun i _ => (markedF_positive_cusp_weight P (a i) (p i) (hp i)
      (((mem_stableGenusAllocations w N p a).mp ha).2 i) x hx).le)
  refine ⟨sum_nonneg hnon,?_⟩
  have ht (a : Fin w → Fin (N+1)) (ha : a ∈ stableGenusAllocations w N p) :
      (∏ i, markedF P (a i) (p i) x) ≤
        (C^w * (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
          Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)) *
            ∏ i, gammaWeight (complexity (a i) (p i)) := by
    have has := (mem_stableGenusAllocations w N p a).mp ha
    calc
      _ ≤ ∏ i, C * componentScale (a i) (p i) (inverseY x) := by
        apply prod_le_prod₀
        · intro i _
          exact (markedF_positive_cusp_weight P (a i) (p i) (hp i) (has.2 i) x hx).le
        · intro i _
          have hb := hbound (a i) (p i) (hp i) (has.2 i) (inverseY x) hY
          rwa [heY] at hb
      _ = C^w * ∏ i, componentScale (a i) (p i) (inverseY x) := by
        rw [prod_mul_distrib]
        simp only [prod_const,card_univ,Fintype.card_fin]
      _ = _ := by
        rw [component_product_factorization w N p a ha (inverseY x) hY]
        ring
  calc
    _ ≤ ∑ a ∈ stableGenusAllocations w N p,
      (C^w * (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
        Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)) *
          ∏ i, gammaWeight (complexity (a i) (p i)) := sum_le_sum ht
    _ = _ := by simp only [genusGammaSum,mul_sum]

/-- The full exact Gamma convolution bound on that actual Phi genus sum.
No p-dependent genus exponential replaces the source action scale. -/
theorem actual_stable_genus_gamma_bound (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w N : ℕ) (p : Fin w → ℕ), (∀ i, 1 ≤ p i) →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      Real.sqrt (totalComplexity w N p : ℝ) * stableGenusValue P w N p x ≤
        (C^w * (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
          Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)) *
            (Real.sqrt (w : ℝ) * (3 : ℝ)^w * ((totalComplexity w N p - w).factorial : ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := actual_stable_genus_envelope P
  refine ⟨C,hC,?_⟩
  intro w N p hp x hx
  let K := C^w * (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
    Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_pos hC _).le (by positivity))
      (pow_pos (inv_pos.mpr (Analysis.marked_Z_pos _ (inverseY_branch x hx).1)) _).le)
        (Real.rpow_pos_of_pos (r_pos _ (inverseY_branch x hx).1) _).le
  calc
    _ ≤ Real.sqrt (totalComplexity w N p : ℝ) * (K * genusGammaSum w N p) :=
      mul_le_mul_of_nonneg_left (hbound w N p hp x hx).2 (Real.sqrt_nonneg _)
    _ = K * (Real.sqrt (totalComplexity w N p : ℝ) * genusGammaSum w N p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (actual_genus_gamma_sqrt_bound w N p) hK

end WP.V5.Stage1.StableGenusGamma

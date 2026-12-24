import Papers.WP.Proof.Coefficients.V5StableGenusGamma.GammaComparison

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableParentProfile
open WP.TightSeparating WP.V5.Stage1.StableGenusGamma

/-- Compare the actual genus convolution with any positive parent complexity.
The exact factorial shift and square-root ratio are retained; no Stirling or
unspecified polynomial estimate is an assumption. -/
lemma shifted_gamma_ratio_bound (w N : ℕ) (p : Fin w → ℕ) (hp : ℕ)
    (hhp : 1 ≤ hp) (hH : 1 ≤ totalComplexity w N p) :
    genusGammaSum w N p / gammaWeight hp ≤
      (Real.sqrt (hp : ℝ) / Real.sqrt (totalComplexity w N p : ℝ)) *
        (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
          ((totalComplexity w N p - w).factorial : ℝ) / ((hp-1).factorial : ℝ) := by
  have hHp : 0 < Real.sqrt (totalComplexity w N p : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < totalComplexity w N p by omega))
  have hΓ : Real.Gamma (hp : ℝ) = ((hp-1).factorial : ℝ) := by
    have he : hp = (hp-1)+1 := by omega
    rw [he,Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial]
    simp only [Nat.add_sub_cancel]
  have hs : genusGammaSum w N p ≤
      (Real.sqrt (w : ℝ) * (3 : ℝ)^w * ((totalComplexity w N p-w).factorial : ℝ)) /
        Real.sqrt (totalComplexity w N p : ℝ) := by
    apply (le_div_iff₀ hHp).mpr
    simpa only [mul_comm] using actual_genus_gamma_sqrt_bound w N p
  calc
    _ = genusGammaSum w N p * Real.sqrt (hp : ℝ) / ((hp-1).factorial : ℝ) := by
      rw [gammaWeight,hΓ,div_div_eq_mul_div]
    _ ≤ ((Real.sqrt (w : ℝ) * (3 : ℝ)^w * ((totalComplexity w N p-w).factorial : ℝ)) /
        Real.sqrt (totalComplexity w N p : ℝ)) * Real.sqrt (hp : ℝ) / ((hp-1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.StableParentProfile

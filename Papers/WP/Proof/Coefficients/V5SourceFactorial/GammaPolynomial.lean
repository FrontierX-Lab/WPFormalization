import Papers.WP.Proof.Coefficients.V5SourceFactorial.FiniteRatio
import Papers.WP.Proof.Coefficients.V5StableParentProfile.GammaRatio

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SourceFactorial
open WP.TightSeparating WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile

lemma parent_sqrt_ratio_bound (g H : ℕ) (hg : 1 ≤ g) (hH : g ≤ H) :
    Real.sqrt (complexity g 1 : ℝ) / Real.sqrt (H : ℝ) ≤ Real.sqrt 2 := by
  have hHp : 0 < Real.sqrt (H : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < H by omega))
  have hcomp : (complexity g 1 : ℝ) ≤ 2*(H : ℝ) := by
    exact_mod_cast (show complexity g 1 ≤ 2*H by unfold complexity;omega)
  apply (div_le_iff₀ hHp).mpr
  calc
    _ ≤ Real.sqrt (2*(H : ℝ)) := Real.sqrt_le_sqrt hcomp
    _ = _ := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _

lemma deficit_exponent_identity (g H w : ℕ) (hg : 1 ≤ g) (hw : w ≤ H) :
    ((H-w : ℕ) : ℤ)-((2*g-2 : ℕ) : ℤ) =
      1-((complexity g 1 : ℤ)-(H : ℤ))-(w : ℤ) := by
  have hc : complexity g 1 = 2*g-1 := by unfold complexity;omega
  rw [hc,Int.ofNat_sub hw,Int.ofNat_sub (by omega : 2 ≤ 2*g),Int.ofNat_sub (by omega : 1 ≤ 2*g)]
  push_cast
  ring

/-- The actual stable-genus Gamma sum has exactly the source polynomial
power, including the exponent +1 when the factorial surplus equals one. -/
lemma actual_gamma_polynomial_bound (g w N : ℕ) (p : Fin w → ℕ)
    (hg : 2 ≤ g) (hH : g ≤ totalComplexity w N p)
    (hlo : g ≤ totalComplexity w N p-w+1)
    (hhi : totalComplexity w N p-w ≤ 2*g-1) :
    genusGammaSum w N p / gammaWeight (complexity g 1) ≤
      (2 * Real.sqrt 2 * (Real.sqrt (w : ℝ) * (3 : ℝ)^w)) *
        (g : ℝ)^(((totalComplexity w N p-w : ℕ) : ℤ)-((2*g-2 : ℕ) : ℤ)) := by
  have hp : 1 ≤ complexity g 1 := by unfold complexity;omega
  have hposH : 1 ≤ totalComplexity w N p := by omega
  have hΓ := shifted_gamma_ratio_bound w N p (complexity g 1) hp hposH
  have hc : complexity g 1-1 = 2*g-2 := by unfold complexity;omega
  rw [hc] at hΓ
  have hroot := parent_sqrt_ratio_bound g (totalComplexity w N p) (by omega) hH
  have hfactorial := finite_factorial_deficit_bound g (totalComplexity w N p-w) hg hlo hhi
  have hQ : 0 ≤ Real.sqrt (w : ℝ) * (3 : ℝ)^w := by positivity
  have hfac : 0 ≤ ((totalComplexity w N p-w).factorial : ℝ) / ((2*g-2).factorial : ℝ) := by positivity
  calc
    _ ≤ (Real.sqrt (complexity g 1 : ℝ) / Real.sqrt (totalComplexity w N p : ℝ)) *
        (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
          (((totalComplexity w N p-w).factorial : ℝ) / ((2*g-2).factorial : ℝ)) := by
      simpa only [mul_div_assoc] using hΓ
    _ ≤ Real.sqrt 2 * (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
          (((totalComplexity w N p-w).factorial : ℝ) / ((2*g-2).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hQ) hfac
    _ ≤ Real.sqrt 2 * (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
          (2 * (g : ℝ)^(((totalComplexity w N p-w : ℕ) : ℤ)-((2*g-2 : ℕ) : ℤ))) :=
      mul_le_mul_of_nonneg_left hfactorial (mul_nonneg (Real.sqrt_nonneg _) hQ)
    _ = _ := by ring

end WP.V5.Stage1.SourceFactorial

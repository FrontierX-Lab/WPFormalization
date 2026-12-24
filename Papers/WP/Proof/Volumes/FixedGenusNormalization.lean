import Papers.WP.Proof.Volumes.FixedGenusNumerator
import Papers.WP.Proof.Statements.ChainDefinitions

/-! Exact coefficient-to-volume normalization with three marked derivatives.
The formula has no truncated negative factorials, so genus zero and genus one
are included in the same expression. -/
noncomputable section
namespace WP.FixedGenus

lemma derivative_coefficient_volume (P : PsiTheory) (g p n : ℕ) :
    realCoeff (iteratedDeriv p (Phi P g)) n =
      volumeModel P g (n+p) / ((2*Real.pi^2)^(dimension g (n+p))*(n.factorial:ℝ)) := by
  rw [realCoeff,coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
    PositiveConvolution.Phi_iteratedDeriv_zero]
  have he : ((shifted P g (List.replicate (n+p) 0) 0:ℂ)/(n.factorial:ℂ)).re =
      shifted P g (List.replicate (n+p) 0) 0/(n.factorial:ℝ) := by norm_cast
  rw [he]
  simp only [volumeModel,mixedBracket,List.sum_replicate,nsmul_zero,pow_zero,one_mul,
    deficit,List.length_replicate,Nat.sub_zero]
  field_simp [Real.pi_ne_zero]

lemma normalizedVolume_third_coefficient (P : PsiTheory) (g n : ℕ) :
    normalizedVolume P g (n+3) =
      (Real.pi^2/2)^g * realCoeff (iteratedDeriv 3 (Phi P g)) n * (n.factorial:ℝ) /
        (((2*g+n).factorial:ℝ)*2^n) := by
  rw [derivative_coefficient_volume]
  have hd : dimension g (n+3) = 3*g+n := by unfold dimension;omega
  have hc : 2*g+(n+3)-3 = 2*g+n := by omega
  rw [normalizedVolume,hd,hc]
  have he : (2*Real.pi^2)^(3*g+n) =
      (Real.pi^2/2)^g*(4*Real.pi^2)^(2*g+n)/2^n := by
    apply (eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)).mpr
    have hb : (2*Real.pi^2)^3 = (Real.pi^2/2)*(4*Real.pi^2)^2 := by ring
    have hb' : (2*Real.pi^2)*2 = 4*Real.pi^2 := by ring
    calc
      _ = ((2*Real.pi^2)^3)^g*((2*Real.pi^2)*2)^n := by
        simp only [pow_add,pow_mul,mul_pow];ring
      _ = ((Real.pi^2/2)*(4*Real.pi^2)^2)^g*(4*Real.pi^2)^n := by rw [hb,hb']
      _ = _ := by simp only [pow_add,pow_mul,mul_pow];ring
  rw [he]
  field_simp [Real.pi_ne_zero]

lemma normalizedVolume_exponential_identity (P : PsiTheory) (g n : ℕ) :
    normalizedVolume P g (n+3) * (2*xCritical)^(n+3) =
      (8*xCritical^3*(Real.pi^2/2)^g) *
        (realCoeff (iteratedDeriv 3 (Phi P g)) n*xCritical^n) *
          ((n.factorial:ℝ)/(n+2*g).factorial) := by
  rw [normalizedVolume_third_coefficient,Nat.add_comm n (2*g),pow_add,mul_pow]
  field_simp
  ring

lemma factorial_ratio_eq (n k : ℕ) :
    (n.factorial:ℝ)/(n+k).factorial = 1/((n+1).ascFactorial k:ℝ) := by
  rw [←Nat.factorial_mul_ascFactorial,Nat.cast_mul]
  field_simp

lemma factorial_ratio_polynomial_bounds (n k : ℕ) :
    1/((k+1)^k*((n:ℝ)+1)^k) ≤ (n.factorial:ℝ)/(n+k).factorial ∧
      (n.factorial:ℝ)/(n+k).factorial ≤ 1/((n:ℝ)+1)^k := by
  rw [factorial_ratio_eq]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hlo : ((n:ℝ)+1)^k ≤ ((n+1).ascFactorial k:ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (n+1) k
  have hhi : ((n+1).ascFactorial k:ℝ) ≤ (k+1)^k*((n:ℝ)+1)^k := by
    have hb : ((n+1).ascFactorial k:ℝ) ≤ ((n:ℝ)+(k:ℝ))^k := by
      exact_mod_cast Nat.ascFactorial_le_pow_add n k
    calc
      _ ≤ ((n:ℝ)+(k:ℝ))^k := hb
      _ ≤ (((k:ℝ)+1)*((n:ℝ)+1))^k := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]
      _ = _ := by rw [mul_pow]
  exact ⟨one_div_le_one_div_of_le (by positivity) hhi,
    one_div_le_one_div_of_le (by positivity) hlo⟩

end WP.FixedGenus

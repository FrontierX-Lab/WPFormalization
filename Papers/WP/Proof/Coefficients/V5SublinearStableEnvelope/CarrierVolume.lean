import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.CompactScalars
import Papers.WP.Proof.Volumes.IndependentCuspRatios
import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set WP.Analysis WP.V5.Stage1.StableEnvelope WP.V5.DenseGeometry

lemma normalized_volume_eq_marked_zero (P : PsiTheory) (g p : ℕ) :
    volumeModel P g p / physicalP^(dimension g p) = markedF P g p 0 := by
  simpa only [realCoeff,coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,
    div_one,mul_one,zero_add,physicalP,markedF,Complex.ofReal_zero] using
      (marked_realCoeff_volume_independent P g p 0).symm

lemma literal_zero_scale_bound (g p : ℕ) (hs : Stable g p)
    (C : ℝ) (hC : 1 ≤ C)
    (hS : C⁻¹ ≤ sourceAction 0 ∧ sourceAction 0 ≤ C)
    (hR : C⁻¹ ≤ sourceRho 0 ∧ sourceRho 0 ≤ C) :
    literalScale g p 0 ≤ Real.Gamma (complexity g p : ℝ) * C^(complexity g p+p) := by
  have hh : 1 ≤ complexity g p := by unfold complexity Stable at *;omega
  have hCp : 0 < C := by linarith
  have hSp : 0 < sourceAction 0 := (inv_pos.mpr hCp).trans_le hS.1
  have hRp : 0 < sourceRho 0 := (inv_pos.mpr hCp).trans_le hR.1
  have hg : 0 ≤ Real.Gamma (complexity g p : ℝ) :=
    (Real.Gamma_pos_of_pos (by exact_mod_cast (show 0 < complexity g p by omega))).le
  have hfour : ((4 : ℝ)⁻¹)^g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt (complexity g p : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ complexity g p by exact_mod_cast hh)
  have hgamma : Real.Gamma (complexity g p : ℝ) / Real.sqrt (complexity g p : ℝ) ≤
      Real.Gamma (complexity g p : ℝ) := div_le_self hg hsqrt
  have hSpow : ((sourceAction 0)⁻¹)^(complexity g p) ≤ C^(complexity g p) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hSp.le) ((inv_le_comm₀ hCp hSp).mp hS.1) _
  have hRpow : Real.rpow (sourceRho 0) ((p : ℝ)/2) ≤ C^p := by
    calc
      _ ≤ Real.rpow C ((p : ℝ)/2) := Real.rpow_le_rpow hRp.le hR.2 (by positivity)
      _ ≤ Real.rpow C (p : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by have hp0 := Nat.cast_nonneg (α := ℝ) p;linarith)
      _ = _ := Real.rpow_natCast _ _
  calc
    literalScale g p 0 ≤ 1 * Real.Gamma (complexity g p : ℝ) * C^(complexity g p)*C^p := by
      unfold literalScale
      gcongr
      exact (Real.rpow_pos_of_pos hRp _).le
    _ = _ := by rw [pow_add];ring

/-- The actual normalized carrier volume has a single factorial envelope for
all stable genus/cusp types. The exponent is exactly m+1 and the factorial m-1. -/
theorem normalized_volume_factorial_bound (P : PsiTheory) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g p : ℕ, Stable g p →
      volumeModel P g p / physicalP^(dimension g p) ≤
        C^(complexity g p+1)*((complexity g p-1).factorial : ℝ) := by
  obtain ⟨A₀,hA₀,hupper⟩ := literal_stable_envelope P
  obtain ⟨B,hB,hcompact⟩ := compact_scalar_bounds 0 ⟨le_rfl,xCritical_pos_parameter⟩
  let A := max A₀ 1
  have hA : 1 ≤ A := le_max_right _ _
  have hBA : 1 ≤ A*B^2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB)
  refine ⟨A*B^2,hBA,?_⟩
  intro g p hs
  have hm : 1 ≤ complexity g p := by unfold Stable complexity at *;omega
  have hp : p ≤ complexity g p+2 := by unfold complexity;omega
  have hscale := (literalScale_pos g p hs 0 ⟨le_rfl,xCritical_pos_parameter⟩).le
  have hzero := hcompact 0 ⟨le_rfl,le_rfl⟩
  have hscaleBound := literal_zero_scale_bound g p hs B hB hzero.2.2.2 hzero.2.1
  have hcost : A*B^(complexity g p+p) ≤ (A*B^2)^(complexity g p+1) := by
    have hApow : A ≤ A^(complexity g p+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ complexity g p+1 by omega)
    have hBpow : B^(complexity g p+p) ≤ B^(2*(complexity g p+1)) :=
      pow_le_pow_right₀ hB (by omega)
    have hh := mul_le_mul hApow hBpow (by positivity : 0 ≤ B^(complexity g p+p))
      (by positivity : 0 ≤ A^(complexity g p+1))
    simpa only [mul_pow,←pow_mul] using hh
  have hGamma : 0 ≤ Real.Gamma (complexity g p : ℝ) :=
    (Real.Gamma_pos_of_pos (by exact_mod_cast (show 0 < complexity g p by omega))).le
  have hfac : Real.Gamma (complexity g p : ℝ) = ((complexity g p-1).factorial : ℝ) := by
    conv_lhs => rw [show complexity g p=(complexity g p-1)+1 by omega]
    rw [Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial]
  rw [normalized_volume_eq_marked_zero]
  calc
    markedF P g p 0 ≤ A₀*literalScale g p 0 := hupper g p hs 0 ⟨le_rfl,xCritical_pos_parameter⟩
    _ ≤ A*literalScale g p 0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hscale
    _ ≤ A*(Real.Gamma (complexity g p : ℝ)*B^(complexity g p+p)) :=
      mul_le_mul_of_nonneg_left hscaleBound (by linarith)
    _ = Real.Gamma (complexity g p : ℝ)*(A*B^(complexity g p+p)) := by ring
    _ ≤ Real.Gamma (complexity g p : ℝ)*(A*B^2)^(complexity g p+1) :=
      mul_le_mul_of_nonneg_left hcost hGamma
    _ = _ := by rw [hfac];ring

end WP.V5.Stage1.SublinearEnvelope

import Papers.WP.Proof.Marked.NormalizedModel
import Papers.WP.Proof.Analysis.V5Foundations.ActualHarmonicVariance
/-! Exact same-model normalization before any Gaussian estimate. Every formula
uses the original closed normalized A/Theta family, including critical Y. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsMarkedHarmonicProof
open WP.Analysis Set

lemma central_gaussian_marked_prefactor (h:ℕ) (hh:1≤h) (Y:ℝ) (hY:Y∈Icc 0 y₀) :
    (Real.sqrt (2*Real.pi*(h:ℝ)*harmonicVariance Y))⁻¹=
      Real.sqrt (A Y*Theta Y/(Real.pi*(h:ℝ))) := by
  have hA := marked_A_pos Y hY
  have hΘ := marked_Theta_pos Y hY
  have hhp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hv := (WP.V5.FoundationsVarianceProof.harmonic_variance_moment_identity_proved Y hY).2
  have he : 2*Real.pi*(h:ℝ)*(1/(2*A Y*Theta Y))=(Real.pi*(h:ℝ))/(A Y*Theta Y) := by field_simp
  rw [hv,he,Real.sqrt_div (by positivity : 0≤Real.pi*(h:ℝ)),
    Real.sqrt_div (by positivity : 0≤A Y*Theta Y),inv_div]

lemma model_harmonic_mass_factor (g p:ℕ) (Y:ℝ) (hY:Y∈Icc 0 y₀) :
    model g (List.replicate p 0) Y=
      (Real.Gamma (complexity g p)/(4:ℝ)^g*(A Y)⁻¹^(complexity g p))*
        harmonicSumMass Y (complexity g p) (dimension g p) := by
  have hb : (barH Y 1).re≠0 := (barH_one_re_pos Y hY).ne'
  have he := harmonicSumMass_eq_normalized_coeff Y hY (complexity g p) (dimension g p)
  have hpow : (A Y)⁻¹^(complexity g p)*((barH Y 1).re)^(complexity g p)=(3:ℝ)^(complexity g p) := by
    rw [← mul_pow]
    congr 1
    change (((barH Y 1).re/3)⁻¹)*(barH Y 1).re=3
    field_simp
  dsimp only [model]
  simp only [List.length_replicate,deficit,List.sum_replicate]
  change (3:ℝ)^(complexity g p)*Real.Gamma (complexity g p)/(4:ℝ)^g*
    harmonicCoeff Y (complexity g p) (dimension g p)=_
  rw [he]
  calc
    _=(Real.Gamma (complexity g p)/(4:ℝ)^g)*
        ((A Y)⁻¹^(complexity g p)*((barH Y 1).re)^(complexity g p))*
          harmonicCoeff Y (complexity g p) (dimension g p) := by rw [hpow];ring
    _=_ := by ring

lemma normalized_marked_harmonic_ratio_exact (g p:ℕ) (hg:2≤g) (hp:1≤p)
    (Y:ℝ) (hY:Y∈Icc 0 y₀) :
    normalizedMarkedModel g p Y/model g (List.replicate p 0) Y=
      (Real.sqrt (2*Real.pi*(complexity g p:ℝ)*harmonicVariance Y))⁻¹/
        harmonicSumMass Y (complexity g p) (dimension g p) := by
  have hh : 1≤complexity g p := by unfold complexity;omega
  have hA := marked_A_pos Y hY
  have hΓ : 0<Real.Gamma (complexity g p) := Real.Gamma_pos_of_pos (by exact_mod_cast (show 0<complexity g p by omega))
  have hc : Real.Gamma (complexity g p)/(4:ℝ)^g*(A Y)⁻¹^(complexity g p)≠0 := by positivity
  rw [model_harmonic_mass_factor g p Y hY]
  change (Real.Gamma (complexity g p)/(4:ℝ)^g*(A Y)⁻¹^(complexity g p))*
    Real.sqrt (A Y*Theta Y/(Real.pi*(complexity g p:ℝ)))/_= _
  rw [← central_gaussian_marked_prefactor (complexity g p) hh Y hY]
  exact mul_div_mul_left _ _ hc

end WP.V5.FoundationsMarkedHarmonicProof

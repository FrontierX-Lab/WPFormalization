import Papers.WP.Proof.Marked.UnmarkedReduction
import Papers.WP.Proof.Analysis.CoefficientScaling
import Papers.WP.Proof.Statements.HarmonicComparison
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsProof
open Set Real

lemma harmonic_coefficient_zero_scaling (h m : ℕ) :
    harmonicCoeff 0 h m = (Real.pi^2/2)^m*
      realCoeff (fun z : ℂ => (H 0 z)⁻¹^h) m := by
  unfold harmonicCoeff
  have he : (fun z : ℂ => (barH 0 z)⁻¹^h) =
      (fun z : ℂ => (H 0 ((r 0:ℂ)*z))⁻¹^h) := by
    funext z
    simp only [barH,ite_eq_right (ne_of_lt y₀_pos),a_zero,Complex.ofReal_one,Complex.ofReal_zero,div_one]
  rw [he,WP.Analysis.realCoeff_comp_mul_left (fun z : ℂ => (H 0 z)⁻¹^h) (r 0) m,r_zero_parameter]

/-- Exact H.43 normalization, spelling out the already defined WP harmonic
model so this proof module does not import its future public target leaf. -/
theorem wp_harmonic_model_scaling_proved (g : ℕ) (d : List ℕ)
    (_hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    (4:ℝ)^d.sum*3^(complexity g d.length)*Gamma (complexity g d.length)/(4:ℝ)^g*
      (2*Real.pi^2)^(deficit g d)*
        realCoeff (fun z : ℂ => (H 0 z)⁻¹^(complexity g d.length)) (deficit g d) =
      4^(dimension g d.length)*model g d 0 := by
  let m := deficit g d
  have hdim : dimension g d.length = d.sum+m := by dsimp [m,deficit];omega
  have hpow : (4:ℝ)^(dimension g d.length)*(Real.pi^2/2)^m =
      4^d.sum*(2*Real.pi^2)^m := by
    calc
      _ = 4^d.sum*((4:ℝ)*(Real.pi^2/2))^m := by rw [hdim,pow_add,mul_pow];ring
      _ = _ := by rw [show (4:ℝ)*(Real.pi^2/2)=2*Real.pi^2 by ring]
  unfold model
  rw [harmonic_coefficient_zero_scaling]
  calc
    _ = (3^(complexity g d.length)*Gamma (complexity g d.length)/(4:ℝ)^g*
        realCoeff (fun z : ℂ => (H 0 z)⁻¹^(complexity g d.length)) m)*
          (4^d.sum*(2*Real.pi^2)^m) := by dsimp [m];ring
    _ = (3^(complexity g d.length)*Gamma (complexity g d.length)/(4:ℝ)^g*
        realCoeff (fun z : ℂ => (H 0 z)⁻¹^(complexity g d.length)) m)*
          (4^(dimension g d.length)*(Real.pi^2/2)^m) := by rw [hpow]
    _ = _ := by dsimp [m];ring

lemma mixedBracket_normalized_zero_scaling (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hd : d.sum ≤ dimension g d.length) :
    mixedBracket P g d = 4^(dimension g d.length)*normalized P g d 0 := by
  have hdim : dimension g d.length = d.sum+deficit g d := by unfold deficit;omega
  have hpow : (4:ℝ)^(dimension g d.length)*(Real.pi^2/2)^(deficit g d) =
      4^d.sum*(2*Real.pi^2)^(deficit g d) := by
    calc
      _ = 4^d.sum*((4:ℝ)*(Real.pi^2/2))^(deficit g d) := by
        rw [hdim,pow_add,mul_pow];ring
      _ = _ := by rw [show (4:ℝ)*(Real.pi^2/2)=2*Real.pi^2 by ring]
  simp only [mixedBracket,normalized,ite_eq_right (ne_of_lt y₀_pos),a_zero,one_pow,one_mul,r_zero_parameter]
  rw [←mul_assoc,hpow]

lemma wp_harmonic_ratio_exact (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    mixedBracket P g d /
      ((4:ℝ)^d.sum*3^(complexity g d.length)*Gamma (complexity g d.length)/(4:ℝ)^g*
        (2*Real.pi^2)^(deficit g d)*
          realCoeff (fun z : ℂ => (H 0 z)⁻¹^(complexity g d.length)) (deficit g d)) =
      ratio P g d 0 := by
  rw [wp_harmonic_model_scaling_proved g d hs hd,mixedBracket_normalized_zero_scaling P g d hd]
  exact mul_div_mul_left _ _ (by positivity : (4:ℝ)^(dimension g d.length)≠0)

end WP.V5.FoundationsProof

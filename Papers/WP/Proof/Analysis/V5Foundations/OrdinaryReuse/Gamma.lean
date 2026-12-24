import Math.Analysis.StirlingBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
namespace WP.V5.FoundationsOrdinaryReuse
open Set Filter MeasureTheory
open scoped Topology

theorem beta_integral_real_proved (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (∫ t : ℝ in (0)..1, Real.rpow t (α-1)*Real.rpow (1-t) (β-1)) =
      Real.Gamma α*Real.Gamma β/Real.Gamma (α+β) := by
  apply Complex.ofReal_injective
  have he : Complex.betaIntegral (α : ℂ) (β : ℂ) =
      Complex.ofReal (∫ t : ℝ in (0)..1, Real.rpow t (α-1)*Real.rpow (1-t) (β-1)) := by
    rw [Complex.betaIntegral,←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    change (t : ℂ)^((α : ℂ)-1)*(1-(t : ℂ))^((β : ℂ)-1) =
      Complex.ofReal (Real.rpow t (α-1)*Real.rpow (1-t) (β-1))
    rw [Complex.ofReal_mul]
    have ha := Complex.ofReal_cpow ht'.1 (α-1)
    have hb := Complex.ofReal_cpow (sub_nonneg.mpr ht'.2) (β-1)
    simpa only [Real.rpow_eq_pow,Complex.ofReal_sub,Complex.ofReal_one] using
      (congrArg₂ (fun a b : ℂ => a*b) ha hb).symm
  rw [←he,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hα) (by simpa using hβ)]
  simp only [←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.ofReal_mul,Complex.ofReal_div]

theorem stirling_first_relative_remainder_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(n.factorial : ℝ)/(Real.sqrt (2*Real.pi*n)*((n : ℝ)/Real.exp 1)^n)-1| ≤ C/(n : ℝ) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro n hn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnp.ne'
  let A : ℝ := Real.sqrt (2*Real.pi*n)*((n : ℝ)/Real.exp 1)^n
  have hA : 0 < A := by dsimp [A];positivity
  have hLA : Real.log A = ((n : ℝ)+1/2)*Real.log n-n+Real.log (2*Real.pi)/2 := by
    dsimp [A]
    rw [Real.log_mul (by positivity : Real.sqrt (2*Real.pi*n) ≠ 0) (by positivity),
      Real.log_sqrt (by positivity),Real.log_mul (by positivity : 2*Real.pi ≠ 0) hn0,
      Real.log_pow,Real.log_div hn0 (Real.exp_ne_zero _),Real.log_exp]
    ring
  have he := WP.Analysis.abs_log_factorial_stirling_error_le (n := n) (by omega)
  rw [←hLA] at he
  have hsmall : |Real.log (n.factorial : ℝ)-Real.log A| ≤ 1 := by
    apply he.trans
    apply (div_le_one (by positivity : 0 < 12*(n : ℝ))).mpr
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx := Real.abs_exp_sub_one_le hsmall
  rw [Real.exp_sub,Real.exp_log (by positivity : 0 < (n.factorial : ℝ)),Real.exp_log hA] at hx
  change |(n.factorial : ℝ)/A-1| ≤ _
  calc
    _ ≤ 2*|Real.log (n.factorial : ℝ)-Real.log A| := hx
    _ ≤ 2*(1/(12*(n : ℝ))) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = (1/6 : ℝ)/(n : ℝ) := by ring
    _ ≤ 1/(n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hnp.le

end WP.V5.FoundationsOrdinaryReuse

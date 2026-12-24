import Papers.WP.Proof.Spectral.Huang.Simple.RepetitionAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open WP.V5.Spectral.RetainedProof MeasureTheory Set Real

lemma repetition_term_zero_above (f W : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (j : ℕ) (x : ℝ) (hx : 0<x) (hcut : T/((j+1:ℕ):ℝ)<x) :
    repetitionTerm f W j x=0 := by
  have hν : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
  have hh : T<((j+1:ℕ):ℝ)*x := by nlinarith [(div_lt_iff₀ hν).mp hcut]
  have he := hf.2.2.2.2.2 _ (by rw [abs_of_pos (mul_pos hν hx)];exact hh)
  simp only [repetitionTerm,he,mul_zero,zero_div,zero_mul]

lemma repetition_term_measurable (f W : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hW : Measurable W) (j : ℕ) : Measurable (repetitionTerm f W j) := by
  exact (((measurable_id.pow_const 2).mul
    (hf.2.2.1.comp (measurable_const.mul measurable_id))).div
      (measurable_const.mul (continuous_sinh.measurable.comp
        ((measurable_const.mul measurable_id).div_const 2)))).mul hW

/-- The sharp pointwise estimate uses nu*x <= 2*sinh(nu*x/2), not a
constant bound on the integration interval. Its integral retains T^2/2. -/
lemma repetition_term_sharp_pointwise (f W : ℝ → ℝ) (T B M : ℝ) (d : ℕ)
    (hf : HuangTest f T B) (hM : 0≤M)
    (hW : ∀x:ℝ,0<x → |W x|≤M*(1+x)^d*exp x)
    (j : ℕ) (x : ℝ) (hx : 0<x) (hcut : x≤T/((j+1:ℕ):ℝ)) :
    |repetitionTerm f W j x|≤(M*(1+T)^d*exp T*B/((j+1:ℕ):ℝ))*x := by
  have hT : 0≤T := hf.1
  have hB : 0≤B := hf.2.1
  let ν : ℝ := ((j+1:ℕ):ℝ)
  have hν : 0<ν := by dsimp [ν];positivity
  have hν1 : 1≤ν := by dsimp [ν];norm_cast;omega
  have hxT : x≤T := by
    have hh : x*ν≤T := (le_div_iff₀ hν).mp hcut
    nlinarith
  have hden : ν*x≤2*sinh (ν*x/2) := by
    have hh := (self_le_sinh_iff.mpr (by positivity : 0≤ν*x/2))
    linarith
  have hdenpos : 0<2*sinh (ν*x/2) := by
    have hhp : 0<sinh (ν*x/2) := sinh_pos_iff.mpr (by positivity)
    positivity
  have hw := (hW x hx).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0≤1+x) (by linarith : 1+x≤1+T) d) hM)
    (exp_le_exp.mpr hxT) (exp_pos _).le (by positivity)
  have hquot : x^2*|f (ν*x)|/(2*sinh (ν*x/2))≤x*B/ν := by
    calc
      _ ≤ x^2*B/(2*sinh (ν*x/2)) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hf.2.2.2.2.1 _) (sq_nonneg _)) hdenpos.le
      _ ≤ x^2*B/(ν*x) := div_le_div_of_nonneg_left (by positivity) (mul_pos hν hx) hden
      _ = x*B/ν := by field_simp
  calc
    _ = (x^2*|f (ν*x)|/(2*sinh (ν*x/2)))*|W x| := by
      simp only [repetitionTerm,ν,abs_mul,abs_div,abs_pow,abs_of_pos hx,abs_of_pos hdenpos]
    _ ≤ (x*B/ν)*(M*(1+T)^d*exp T) := mul_le_mul hquot hw (abs_nonneg _) (by positivity)
    _ = _ := by dsimp [ν];ring

end WP.V5.Spectral.RecordsProof

import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltUniformExponential
/-! Common actual polynomial moments, with the analytic radius chosen first.
All normalization and variance properties are proved conclusions. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma actual_tilt_uniform_core :
    ∃ R t c C:ℝ,1 < R ∧ 0 < t ∧ 0 < c ∧ 0 < C ∧
      ∀ Y∈Icc (0:ℝ) y₀,∀ ρ∈Ioo (0:ℝ) R,
        (∀n:ℕ,0 < tiltedMass Y ρ n) ∧ HasSum (tiltedMass Y ρ) 1 ∧
        HasSum (fun n:ℕ => (n:ℝ)*tiltedMass Y ρ n) (harmonicTiltMean Y ρ) ∧
        Summable (fun n:ℕ => ((n:ℝ)-harmonicTiltMean Y ρ)^2*tiltedMass Y ρ n) ∧
        0 < tiltedVariance Y ρ ∧ tiltedVariance Y ρ=ρ*deriv (harmonicTiltMean Y) ρ ∧
        c ≤ tiltedNormalizer Y ρ ∧ tiltedNormalizer Y ρ ≤ C ∧
        c/C ≤ tiltedMass Y ρ 0 ∧ ρ*c/C ≤ tiltedMass Y ρ 1 ∧
        Summable (fun n:ℕ => Real.exp (t*n)*tiltedMass Y ρ n) ∧
        (∑'n:ℕ,Real.exp (t*n)*tiltedMass Y ρ n) ≤ C/c := by
  obtain ⟨R,t,c,C,hR,ht,hc,hC,hBound⟩ := actual_tilt_uniform_exponential
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  refine ⟨min R (1+η/2),t,c,C,lt_min hR (by linarith),ht,hc,hC,?_⟩
  intro Y hY ρ hρ
  have hρR : ρ < R := hρ.2.trans_le (min_le_left _ _)
  have hρOuter : ρ < 1+η := by have he := hρ.2.trans_le (min_le_right _ _);linarith
  have hP := actual_tilt_law hη hzero Y hY ρ hρ.1 hρOuter
  exact ⟨hP.1,hP.2,actual_tilt_mean_hasSum hη hzero Y hY ρ hρ.1 hρOuter,
    actual_tilt_variance_summable hη hzero Y hY ρ hρ.1 hρOuter,
    actual_tilt_variance_pos hη hzero Y hY ρ hρ.1 hρOuter,
    actual_tilt_variance_eq_slope hη hzero Y hY ρ hρ.1 hρOuter,hBound Y hY ρ ⟨hρ.1,hρR⟩⟩

lemma positive_law_shifted_moment (q:ℕ→ℝ) (t B:ℝ) (ht:0 < t)
    (hq:∀n,0 ≤ q n) (hs:Summable (fun n:ℕ => Real.exp (t*n)*q n))
    (hb:(∑'n:ℕ,Real.exp (t*n)*q n) ≤ B) (k:ℕ) :
    Summable (fun n:ℕ => ((n:ℝ)+2)^k*q n) ∧
      (∑'n:ℕ,((n:ℝ)+2)^k*q n) ≤ ((k.factorial:ℝ)/t^k*Real.exp (2*t))*B := by
  let D := (k.factorial:ℝ)/t^k*Real.exp (2*t)
  have hD : 0 ≤ D := by dsimp [D];positivity
  have hpoint (n:ℕ) : ((n:ℝ)+2)^k*q n ≤ D*(Real.exp (t*n)*q n) := by
    have he := mul_le_mul_of_nonneg_right (shifted_power_le_exp t ht k n) (hq n)
    simpa only [D,mul_assoc] using he
  have hS : Summable (fun n:ℕ => ((n:ℝ)+2)^k*q n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hq n)) hpoint (hs.mul_left D)
  refine ⟨hS,?_⟩
  calc
    _ ≤ ∑'n:ℕ,D*(Real.exp (t*n)*q n) := Summable.tsum_le_tsum hpoint hS (hs.mul_left D)
    _ = D*(∑'n:ℕ,Real.exp (t*n)*q n) := tsum_mul_left
    _ ≤ D*B := mul_le_mul_of_nonneg_left hb hD

lemma actual_tilt_uniform_shifted_moments :
    ∃ R:ℝ,1 < R ∧ ∀k:ℕ,∃D:ℝ,0 < D ∧ ∀Y∈Icc (0:ℝ) y₀,∀ρ∈Ioo (0:ℝ) R,
      Summable (fun n:ℕ => ((n:ℝ)+2)^k*tiltedMass Y ρ n) ∧
        (∑'n:ℕ,((n:ℝ)+2)^k*tiltedMass Y ρ n) ≤ D := by
  obtain ⟨R,t,c,C,hR,ht,hc,hC,hcore⟩ := actual_tilt_uniform_core
  refine ⟨R,hR,?_⟩
  intro k
  let D := ((k.factorial:ℝ)/t^k*Real.exp (2*t))*(C/c)
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro Y hY ρ hρ
  have h := hcore Y hY ρ hρ
  exact positive_law_shifted_moment (tiltedMass Y ρ) t (C/c) ht
    (fun n => (h.1 n).le) h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2 k

end WP.V5.FoundationsTiltedSaddleProof

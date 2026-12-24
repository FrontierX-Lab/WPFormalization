import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ProbabilityCenteredMomentBounds
/-! Uniform actual tilted moments on every radius interval bounded away
from zero. The common outer radius is chosen before all interval data. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma actual_tilt_moment_profile :
    ∃ R:ℝ,1 < R ∧ ∀a:ℝ,0 < a → ∃c B M D3 D4:ℝ,
      0 < c ∧ 0 < B ∧ 0 < M ∧ 0 < D3 ∧ 0 < D4 ∧
      ∀Y∈Icc (0:ℝ) y₀,∀ρ∈Ico a R,
        c ≤ tiltedMass Y ρ 0 ∧ c ≤ tiltedMass Y ρ 1 ∧
        c ≤ tiltedVariance Y ρ ∧ tiltedVariance Y ρ ≤ B ∧ |harmonicTiltMean Y ρ| ≤ M ∧
        Summable (fun n:ℕ => |(n:ℝ)-harmonicTiltMean Y ρ|^3*tiltedMass Y ρ n) ∧
        (∑'n:ℕ,|(n:ℝ)-harmonicTiltMean Y ρ|^3*tiltedMass Y ρ n) ≤ D3 ∧
        Summable (fun n:ℕ => |(n:ℝ)-harmonicTiltMean Y ρ|^4*tiltedMass Y ρ n) ∧
        (∑'n:ℕ,|(n:ℝ)-harmonicTiltMean Y ρ|^4*tiltedMass Y ρ n) ≤ D4 := by
  obtain ⟨R,t,c,C,hR,ht,hc,hC,hcore⟩ := actual_tilt_uniform_core
  let L (k:ℕ) := ((k.factorial:ℝ)/t^k*Real.exp (2*t))*(C/c)
  have hL (k:ℕ) : 0 < L k := by dsimp [L];positivity
  refine ⟨R,hR,?_⟩
  intro a ha
  let atom := min 1 a*c/C
  have hatom : 0 < atom := by dsimp [atom];positivity
  let M := L 1+1
  have hM : 0 < M := by dsimp [M];positivity
  refine ⟨atom/2,L 2+1,M,(M+1)^3*L 3,(M+1)^4*L 4,
    by positivity,by positivity,hM,by positivity,by positivity,?_⟩
  intro Y hY ρ hρ
  have hρpos : 0 < ρ := ha.trans_le hρ.1
  rcases hcore Y hY ρ ⟨hρpos,hρ.2⟩ with
    ⟨hpos,hS,hμ,hVS,hVP,hVid,hZlo,hZup,hq0,hq1,hES,hEB⟩
  have hMoment (k:ℕ) : Summable (fun n:ℕ => ((n:ℝ)+2)^k*tiltedMass Y ρ n) ∧
      (∑'n:ℕ,((n:ℝ)+2)^k*tiltedMass Y ρ n) ≤ L k :=
    positive_law_shifted_moment _ t (C/c) ht (fun n => (hpos n).le) hES hEB k
  have hqnonneg (n:ℕ) : 0 ≤ tiltedMass Y ρ n := (hpos n).le
  have hM1 := hMoment 1
  simp only [pow_one] at hM1
  have hMean := probability_mean_shifted_bound _ _ _ hqnonneg hμ hM1.1 hM1.2
  have hMeanBound : |harmonicTiltMean Y ρ| ≤ M := by rw [abs_of_nonneg hMean.1];dsimp [M];linarith
  have hVar : tiltedVariance Y ρ ≤ L 2 := probability_variance_shifted_bound _ _ _ _
    hqnonneg hS hμ hVS.hasSum (hMoment 2).1 (hMoment 2).2
  have hAtom0 : atom ≤ tiltedMass Y ρ 0 := by
    have he := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) a) hc.le) hC.le
    have he' : atom ≤ c/C := by simpa only [atom,one_mul] using he
    exact he'.trans hq0
  have hAtom1 : atom ≤ tiltedMass Y ρ 1 := by
    have he := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((min_le_right (1:ℝ) a).trans hρ.1) hc.le) hC.le
    exact he.trans hq1
  have hLower := probability_variance_two_atoms_lower _ _ _ atom hatom.le hqnonneg hVS.hasSum hAtom0 hAtom1
  have h3 := probability_centered_moment_bound _ _ M (L 3) hM.le hqnonneg hMeanBound 3 (hMoment 3).1 (hMoment 3).2
  have h4 := probability_centered_moment_bound _ _ M (L 4) hM.le hqnonneg hMeanBound 4 (hMoment 4).1 (hMoment 4).2
  exact ⟨by linarith,by linarith,hLower,by linarith,hMeanBound,h3.1,h3.2,h4.1,h4.2⟩

end WP.V5.FoundationsTiltedSaddleProof

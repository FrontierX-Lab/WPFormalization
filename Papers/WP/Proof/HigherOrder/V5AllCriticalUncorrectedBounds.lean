import Papers.WP.Proof.HigherOrder.V5ActualWeightedGaussianCoefficients
import Papers.WP.Proof.HigherOrder.V5PoissonQuotientConvolution
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2 Set

lemma actual_quotient_coefficients_uniform_away_zero (p:ℕ) (hp:1  ≤  p) (j:ℕ)
    (a:ℝ) (ha:a∈Ioo (0:ℝ) xCritical) :
    ∃ D:ℝ, 0 < D ∧ ∀ x∈Ioo (0:ℝ) xCritical, a  ≤  x → |uncorrectedPoissonQuotient p j x|  ≤  D := by
  classical
  choose C hC hbound using fun i:ℕ => actual_gaussian_coefficients_uniform_away_zero p hp i a ha
  have hψ:0 < Psi a := WP.V5.Stage1.NormalizedRadius.actual_mean_pos a ha
  let f (i:ℕ) : ℝ := C i*|PowerSeries.coeff (j-i) (poissonStirlingSeries⁻¹)|/(Psi a)^(j-i)
  let D:ℝ := 1+∑ i∈Finset.range (j+1),f i
  have hf:∀ i,0 ≤ f i := fun i =>
    div_nonneg (mul_nonneg (hC i).le (abs_nonneg _)) (pow_nonneg hψ.le _)
  have hD:0 < D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>hf i))
  refine ⟨D,hD,?_⟩
  intro x hx hax
  have hψx:Psi a  ≤  Psi x := WP.Analysis.Psi_strictMonoOn.monotoneOn ha hx hax
  have hψxp:0 < Psi x := hψ.trans_le hψx
  rw [uncorrected_quotient_convolution]
  calc
    _  ≤  ∑ i∈Finset.range (j+1),
        |gaussianModelCoefficient p i x*PowerSeries.coeff (j-i) (poissonStirlingSeries⁻¹)/(Psi x)^(j-i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ i∈Finset.range (j+1),f i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_div,abs_mul,abs_of_pos (pow_pos hψxp _)]
      calc
        _  ≤  C i*|PowerSeries.coeff (j-i) (poissonStirlingSeries⁻¹)|/(Psi x)^(j-i) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound i x hx hax) (abs_nonneg _))
            (pow_nonneg hψxp.le _)
        _  ≤  f i := div_le_div_of_nonneg_left (mul_nonneg (hC i).le (abs_nonneg _))
          (pow_pos hψ _) (pow_le_pow_left₀ hψ.le hψx _)
    _  ≤  D := by dsimp [D];linarith

lemma all_critical_uncorrected_bounds (p:ℕ) (hp:1  ≤  p) :
    ∀ j:ℕ, 1  ≤  j → ∃ C η:ℝ, 0 < C ∧ 0 < η ∧ η < xCritical ∧
      ∀ x∈Ioo (xCritical-η) xCritical,
        |gaussianModelCoefficient p j x|  ≤  C ∧ |uncorrectedPoissonQuotient p j x|  ≤  C := by
  intro j _
  let a:ℝ := xCritical/2
  have hxc := WP.Analysis.xCritical_pos_parameter
  have ha:a∈Ioo (0:ℝ) xCritical := ⟨by dsimp [a];positivity,by dsimp [a];linarith⟩
  obtain ⟨Ce,hCe,hE⟩ := actual_gaussian_coefficients_uniform_away_zero p hp j a ha
  obtain ⟨Cr,hCr,hR⟩ := actual_quotient_coefficients_uniform_away_zero p hp j a ha
  refine ⟨max Ce Cr,a,hCe.trans_le (le_max_left _ _),ha.1,ha.2,?_⟩
  intro x hx
  have hax:a  ≤  x := by dsimp [a] at *;linarith [hx.1]
  have hxx:x∈Ioo (0:ℝ) xCritical := ⟨ha.1.trans_le hax,hx.2⟩
  exact ⟨(hE x hxx hax).trans (le_max_left _ _),(hR x hxx hax).trans (le_max_right _ _)⟩
end WP.HigherOrder.V5

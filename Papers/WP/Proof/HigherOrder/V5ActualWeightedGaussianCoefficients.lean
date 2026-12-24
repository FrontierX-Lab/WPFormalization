import Papers.WP.Proof.HigherOrder.V5ActualGaussianScaledJets
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder

lemma actual_weighted_gaussian_moments (p:ℕ) (hp:1  ≤  p) (N q:ℕ) :
    ∃ D:ℝ, 0 < D ∧ ∀ x∈Ioo (0:ℝ) xCritical,
      |(Real.sqrt (min 1 (Psi x)))^N*shiftedGaussianR q (extractionExpPolynomial p x N)|  ≤  D := by
  obtain ⟨c,C,hc,hC,hjets⟩ := actual_gaussian_scaled_jets p hp
  let B:ℝ := ∑ i∈Finset.range (N+1),C/c^i
  obtain ⟨D,hD,hbound⟩ := gaussian_jet_scaled_bound N q B
  refine ⟨D,hD,?_⟩
  intro x hx
  rw [extraction_exp_finite_jets]
  apply hbound
  intro n hn
  have hnB : C/c^n  ≤  B := by
    change C/c^n  ≤  ∑ i∈Finset.range (N+1),C/c^i
    exact Finset.single_le_sum (s:=Finset.range (N+1)) (f:=fun i:ℕ=>C/c^i) (a:=n)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  exact ⟨((hjets x hx n).1).trans hnB,((hjets x hx n).2).trans hnB⟩

lemma actual_weighted_gaussian_coefficients (p:ℕ) (hp:1  ≤  p) (j:ℕ) :
    ∃ D:ℝ, 0 < D ∧ ∀ x∈Ioo (0:ℝ) xCritical,
      (min 1 (Psi x))^j*|gaussianModelCoefficient p j x|  ≤  D := by
  obtain ⟨D,hD,hbound⟩ := actual_weighted_gaussian_moments p hp (2*j) 0
  refine ⟨D,hD,?_⟩
  intro x hx
  have hM : 0  ≤  min 1 (Psi x) := (lt_min zero_lt_one (WP.V5.Stage1.NormalizedRadius.actual_mean_pos x hx)).le
  have he : (Real.sqrt (min 1 (Psi x)))^(2*j)=(min 1 (Psi x))^j := by
    rw [pow_mul,Real.sq_sqrt hM]
  have h := hbound x hx
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hM _)] at h
  exact h

lemma actual_gaussian_coefficients_uniform_away_zero (p:ℕ) (hp:1  ≤  p) (j:ℕ)
    (a:ℝ) (ha:a∈Ioo (0:ℝ) xCritical) :
    ∃ D:ℝ, 0 < D ∧ ∀ x∈Ioo (0:ℝ) xCritical, a  ≤  x → |gaussianModelCoefficient p j x|  ≤  D := by
  obtain ⟨D,hD,hbound⟩ := actual_weighted_gaussian_coefficients p hp j
  let m:ℝ := min 1 (Psi a)
  have hm : 0 < m := lt_min zero_lt_one (WP.V5.Stage1.NormalizedRadius.actual_mean_pos a ha)
  refine ⟨D/m^j,by positivity,?_⟩
  intro x hx hax
  have hMx : m  ≤  min 1 (Psi x) := min_le_min_left _ (WP.Analysis.Psi_strictMonoOn.monotoneOn ha hx hax)
  have hpow : m^j  ≤  (min 1 (Psi x))^j := pow_le_pow_left₀ hm.le hMx _
  apply (le_div_iff₀ (pow_pos hm _)).mpr
  exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans
    (by simpa only [mul_comm] using hbound x hx)
end WP.HigherOrder.V5

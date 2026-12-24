import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.CoefficientOperations

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem tauCorrelator_negative_one_cons (L : List ℤ) : tauCorrelator (-1::L) = 0 :=
  tauCorrelator_neg_label _ ⟨-1, by simp, by norm_num⟩

theorem labelledCoefficient_shiftedPartial (L : List ℤ) (k : ℤ) (hk : 0 ≤ k) :
    labelledCoefficient L (shiftedEntry (fun i => MvPowerSeries.pderiv i topologicalTauPotential)
      k.toNat) = tauCorrelator ((k-1)::L) := by
  by_cases h0 : k=0
  · subst k
    simp [shiftedEntry]
  · have hp : 0 ≤ k-1 := by omega
    have hN : k.toNat ≠ 0 := by omega
    have he : (k-1).toNat = k.toNat-1 := by omega
    rw [shiftedEntry, ite_eq_right hN, tauCorrelator,
      labelledCoefficient_cons_right, signedTimeDerivative_of_nonneg _ hp, he]

/-- The exact labelled string equation, including its exceptional genus-zero base. -/
theorem tauCorrelator_string (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k) :
    tauCorrelator (0::L) =
      (∑ j ∈ Finset.range L.length, tauCorrelator ((L[j]!-1)::L.eraseIdx j)) +
      (if L=[0,0] then 1 else 0) := by
  have h := congrArg (labelledCoefficient L) topologicalTauPotential_string
  rw [labelledCoefficient_add] at h
  change labelledCoefficient L (MvPowerSeries.pderiv 0 topologicalTauPotential) =
    labelledCoefficient L (timesSum (shiftedEntry
      (fun i => MvPowerSeries.pderiv i topologicalTauPotential))) +
    labelledCoefficient L stringQuadratic at h
  rw [labelledCoefficient_timesSum L hL, labelledCoefficient_stringQuadratic] at h
  have hs : ∀ j ∈ Finset.range L.length, 0 ≤ L[j]! := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact hL _ (by simp [hj'])
  have ht : (∑ j ∈ Finset.range L.length,
      labelledCoefficient (L.eraseIdx j) (shiftedEntry
        (fun i => MvPowerSeries.pderiv i topologicalTauPotential) L[j]!.toNat)) =
      ∑ j ∈ Finset.range L.length, tauCorrelator ((L[j]!-1)::L.eraseIdx j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact labelledCoefficient_shiftedPartial _ _ (hs j hj)
  rw [ht] at h
  rw [tauCorrelator, labelledCoefficient_cons_right, show (0:ℤ)=(0:ℕ) by rfl,
    signedTimeDerivative_natCast]
  exact h

theorem tauCorrelator_base_zero : tauCorrelator [0,0,0] = 1 := by
  have h := tauCorrelator_string [0,0] (by simp)
  simpa [Finset.sum_range_succ] using h

theorem tauCorrelator_base_one : tauCorrelator [1] = 1/24 := by
  simp only [tauCorrelator, labelledCoefficient, listTimeDerivative_cons,
    listTimeDerivative_nil]
  have hd : signedTimeDerivative (1:ℤ) topologicalTauPotential = tauGradient 1 := by
    rw [show (1:ℤ)=(1:ℕ) by rfl, signedTimeDerivative_natCast, pderiv_topologicalTauPotential]
  rw [hd, coeff_zero_tauGradient, tauLinearCoeff_one]
  norm_num

end WP.Analysis.DifferentialPolynomials

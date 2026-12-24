import Papers.WP.Proof.Intersection.TranslationFlow

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem toFinsupp_erase_toMultiset (d : ℕ →₀ ℕ) (k : ℕ) :
    (d.toMultiset.erase k).toFinsupp = d-Finsupp.single k 1 := by
  ext i
  by_cases hik : i = k
  · subst i
    simp [Multiset.toFinsupp_apply]
  · simp [Multiset.toFinsupp_apply, Multiset.count_erase_of_ne hik, hik]

/-- Exact multi-index form of the translation commutator. -/
theorem translation_iteratedFlows (d : ℕ →₀ ℕ) (p : Jet) :
    evolution 1 (iteratedFlows d p) = iteratedFlows d (evolution 1 p) +
      ∑ k ∈ d.support, (d k) • iteratedFlows (d-Finsupp.single k 1) (loweredFlow k p) := by
  have h := translation_iteratedMultiset d.toMultiset p
  rw [Finset.sum_multiset_map_count] at h
  simpa only [iteratedMultiset, Finsupp.toMultiset_toFinsupp,
    Finsupp.toFinset_toMultiset, Finsupp.count_toMultiset, toFinsupp_erase_toMultiset] using h

theorem multiFactorial_remove (d : ℕ →₀ ℕ) (k : ℕ) (hk : k ∈ d.support) :
    multiFactorial d = d k * multiFactorial (d-Finsupp.single k 1) := by
  have hk' : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
  have hle : Finsupp.single k 1 ≤ d := by
    intro i
    by_cases hi : i = k
    · subst i; simpa using hk'
    · simp [Finsupp.single_eq_of_ne hi]
  have h := multiFactorial_add_single (d-Finsupp.single k 1) k
  rw [tsub_add_cancel_of_le hle] at h
  simpa only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
    Nat.sub_add_cancel hk'] using h

/-- Every Taylor observable satisfies the topological string relation, stated
coefficientwise so the infinite shift of time indices is a finite exact sum. -/
theorem formalEvolution_string_coefficient (d : ℕ →₀ ℕ) (p : Jet) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv 0
      (formalEvolution topologicalInitialJet p)) =
      MvPowerSeries.coeff d (formalEvolution topologicalInitialJet (evolution 1 p)) +
      ∑ k ∈ d.support, MvPowerSeries.coeff (d-Finsupp.single k 1)
        (formalEvolution topologicalInitialJet (loweredFlow k p)) := by
  rw [pderiv_formalEvolution, kdvEvolution_zero]
  simp only [coeff_formalEvolution]
  have hd : iteratedFlows d (dx p) = dx (iteratedFlows d p) := by
    simpa only [kdvEvolution_zero] using iteratedFlows_commute d 0 p
  rw [hd]
  rw [eval_initial_dx_eq_translation, translation_iteratedFlows]
  simp only [map_add, map_sum, map_nsmul, add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [multiFactorial_remove d k hk]
  have hk' : (d k : ℚ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.mp hk
  have hm : (multiFactorial (d-Finsupp.single k 1) : ℚ) ≠ 0 := by
    exact_mod_cast multiFactorial_ne_zero _
  simp only [Nat.cast_mul, nsmul_eq_mul]
  field_simp

end WP.Analysis.DifferentialPolynomials

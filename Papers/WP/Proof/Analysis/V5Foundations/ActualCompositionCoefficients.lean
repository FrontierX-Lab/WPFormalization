import Papers.WP.Proof.Analysis.V5Foundations.ActualPositiveCompositionDefinitions
/-! Exact finite ordered-composition coefficients of arbitrary powers with
zero constant term. All bounded finite functions and factorials are literal. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsLogRecurrenceProof
open WP.Analysis WP.V5.Task2.Foundations

lemma power_coefficient_positive_compositions (P : PowerSeries ℂ)
    (hP : PowerSeries.constantCoeff P=0) (n k : ℕ) :
    PowerSeries.coeff n (P^k) =
      ∑ a ∈ positiveCompositions n k,∏ i,PowerSeries.coeff (a i).val P := by
  classical
  let Q : PowerSeries ℂ := ∑ i : Fin (n+1),PowerSeries.monomial i.val (PowerSeries.coeff i.val P)
  have hQ (j : ℕ) (hj : j≤n) : PowerSeries.coeff j Q = PowerSeries.coeff j P := by
    dsimp only [Q]
    rw [map_sum]
    simp only [PowerSeries.coeff_monomial]
    rw [Finset.sum_eq_single (⟨j,by omega⟩:Fin (n+1))]
    · simp
    · intro b _hb hbj
      apply ite_eq_right
      intro hval
      apply hbj
      exact Fin.ext hval.symm
    · simp
  rw [coeff_pow_eq_of_coeff_eq P Q n (fun j hj => (hQ j hj).symm) k n le_rfl]
  change PowerSeries.coeff n ((∑ i : Fin (n+1),PowerSeries.monomial i.val (PowerSeries.coeff i.val P))^k) = _
  rw [Fintype.sum_pow,map_sum]
  simp_rw [PowerSeries.prod_monomial,PowerSeries.coeff_monomial]
  change (∑ a : Fin k → Fin (n+1),if n=∑ i,(a i).val then ∏ i,PowerSeries.coeff (a i).val P else 0) = _
  unfold positiveCompositions
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hap : ∀ i,0<(a i).val
  · by_cases he : ∑ i,(a i).val=n
    · simp [he,hap]
    · simp [he,hap,Ne.symm he]
  · have hz : ∃ i,(a i).val=0 := by
      push Not at hap
      obtain ⟨i,hi⟩ := hap
      exact ⟨i,by omega⟩
    obtain ⟨i,hi⟩ := hz
    have hpzero : (∏ j : Fin k,PowerSeries.coeff (a j).val P)=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi,PowerSeries.coeff_zero_eq_constantCoeff,hP]
    simp [hpzero]

end WP.V5.FoundationsLogRecurrenceProof

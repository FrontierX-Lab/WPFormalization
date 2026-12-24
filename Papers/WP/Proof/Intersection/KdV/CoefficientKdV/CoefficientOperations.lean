import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.LabelledDerivatives

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem signedTimeDerivative_C (k : ℤ) (a : ℚ) :
    signedTimeDerivative k (MvPowerSeries.C a) = 0 := (signedTimeDerivative k).map_algebraMap a

theorem labelledCoefficient_C (L : List ℤ) (a : ℚ) :
    labelledCoefficient L (MvPowerSeries.C a) = if L=[] then (a:ℝ) else 0 := by
  cases L with
  | nil => simp [labelledCoefficient]
  | cons k L => rw [labelledCoefficient_cons_right, signedTimeDerivative_C,
      labelledCoefficient_zero]; simp

theorem labelledCoefficient_nil_mul (f g : TimeSeries) :
    labelledCoefficient [] (f*g) = labelledCoefficient [] f*labelledCoefficient [] g := by
  simp only [labelledCoefficient, listTimeDerivative_nil,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Rat.cast_mul]

theorem labelledCoefficient_sum {ι : Type*} (s : Finset ι) (L : List ℤ)
    (f : ι → TimeSeries) : labelledCoefficient L (∑ i ∈ s, f i) =
      ∑ i ∈ s, labelledCoefficient L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, labelledCoefficient_add, ih]

/-- Every time prefactor selects exactly one labelled derivative, including
multiplicities of repeated descendant degrees. -/
theorem labelledCoefficient_timesSum (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k)
    (f : ℕ → TimeSeries) :
    labelledCoefficient L (timesSum f) =
      ∑ j ∈ Finset.range L.length,
        labelledCoefficient (L.eraseIdx j) (f (L[j]!.toNat)) := by
  induction L generalizing f with
  | nil => simp [labelledCoefficient]
  | cons k L ih =>
    have hk : 0 ≤ k := hL k (by simp)
    have htail : ∀ a ∈ L, 0 ≤ a := fun a ha => hL a (by simp [ha])
    rw [labelledCoefficient_cons_right, signedTimeDerivative_of_nonneg k hk,
      pderiv_timesSum, labelledCoefficient_add, ih htail]
    simp only [List.length_cons, Finset.sum_range_succ', List.eraseIdx_zero,
      List.getElem!_cons_zero, List.eraseIdx_cons_succ, List.getElem!_cons_succ]
    conv_rhs => rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [labelledCoefficient_cons_right, signedTimeDerivative_of_nonneg k hk]

theorem signedTimeDerivative_X (k : ℤ) (i : ℕ) :
    signedTimeDerivative k (MvPowerSeries.X i : TimeSeries) = if k=(i:ℤ) then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · rw [signedTimeDerivative_of_nonneg k hk]
    by_cases he : k=(i:ℤ)
    · subst k; simp
    · have hne : i ≠ k.toNat := by
        intro hi
        have hh : (i:ℤ) = k := by omega
        exact he hh.symm
      rw [MvPowerSeries.pderiv_X_of_ne hne, ite_eq_right he]
  · rw [signedTimeDerivative_of_neg k (by omega)]
    have he : k ≠ (i:ℤ) := by omega
    simp [he]

theorem labelledCoefficient_X (L : List ℤ) (i : ℕ) :
    labelledCoefficient L (MvPowerSeries.X i : TimeSeries) =
      if L=[(i:ℤ)] then 1 else 0 := by
  cases L with
  | nil => simp [labelledCoefficient]
  | cons k L =>
    rw [labelledCoefficient_cons_right, signedTimeDerivative_X]
    by_cases hk : k=(i:ℤ)
    · subst k
      rw [ite_eq_left rfl]
      have hC : (1 : TimeSeries) = MvPowerSeries.C (1:ℚ) := (map_one _).symm
      rw [hC, labelledCoefficient_C]
      simp
    · rw [ite_eq_right hk, labelledCoefficient_zero]
      simp [hk]

theorem signedTimeDerivative_stringQuadratic (k : ℤ) :
    signedTimeDerivative k stringQuadratic = if k=0 then MvPowerSeries.X 0 else 0 := by
  by_cases hk : 0 ≤ k
  · rw [signedTimeDerivative_of_nonneg k hk, pderiv_stringQuadratic]
    have he : k.toNat=0 ↔ k=0 := by omega
    simp only [he]
  · rw [signedTimeDerivative_of_neg k (by omega)]
    simp [show k ≠ 0 by omega]

theorem labelledCoefficient_stringQuadratic (L : List ℤ) :
    labelledCoefficient L stringQuadratic = if L=[0,0] then 1 else 0 := by
  cases L with
  | nil => simp [labelledCoefficient]
  | cons k L =>
    rw [labelledCoefficient_cons_right, signedTimeDerivative_stringQuadratic]
    by_cases hk : k=0
    · subst k
      rw [ite_eq_left rfl, labelledCoefficient_X]
      simp
    · rw [ite_eq_right hk, labelledCoefficient_zero]
      simp [hk]

end WP.Analysis.DifferentialPolynomials

import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.StringCoefficients

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem labelledCoefficient_pderiv (L : List ℤ) (n : ℕ) (f : TimeSeries) :
    labelledCoefficient L (MvPowerSeries.pderiv n f) = labelledCoefficient ((n:ℤ)::L) f := by
  rw [labelledCoefficient_cons_right, signedTimeDerivative_natCast]

theorem labelledCoefficient_partial_potential (L : List ℤ) (n : ℕ) :
    labelledCoefficient L (MvPowerSeries.pderiv n topologicalTauPotential) =
      tauCorrelator ((n:ℤ)::L) := labelledCoefficient_pderiv L n _

theorem labelledCoefficient_twoPartials (L : List ℤ) (i j : ℕ) :
    labelledCoefficient L (MvPowerSeries.pderiv i (MvPowerSeries.pderiv j topologicalTauPotential)) =
      tauCorrelator ((i:ℤ)::(j:ℤ)::L) := by
  rw [labelledCoefficient_pderiv, labelledCoefficient_partial_potential]
  exact tauCorrelator_perm (List.Perm.swap _ _ _)

theorem labelledCoefficient_two_mul (L : List ℤ) (f : TimeSeries) :
    labelledCoefficient L (2*f) = 2*labelledCoefficient L f := by
  simp only [two_mul, labelledCoefficient_add]

theorem labelledCoefficient_C_mul (L : List ℤ) (a : ℚ) (f : TimeSeries) :
    labelledCoefficient L (MvPowerSeries.C a*f) = (a:ℝ)*labelledCoefficient L f := by
  rw [← MvPowerSeries.smul_eq_C_mul]
  exact labelledCoefficient_smul L a f

theorem labelledCoefficient_antiSum (L : List ℤ) (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    labelledCoefficient L (antiSum n f) = antiSum n (fun i j => labelledCoefficient L (f i j)) := by
  simp only [antiSum, labelledCoefficient_sum]

/-- All-index labelled Virasoro extraction before expanding the product by Leibniz. -/
theorem tauCorrelator_virasoro_raw (n : ℕ) (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k) :
    2*((lenardScale (n+2) : ℝ)*tauCorrelator (((n+1:ℕ):ℤ)::L)) =
      2*(∑ j ∈ Finset.range L.length,
        ((lenardScale (L[j]!.toNat+n+1) : ℝ)/(lenardScale L[j]!.toNat : ℝ))*
          tauCorrelator (((L[j]!.toNat+n:ℕ):ℤ)::L.eraseIdx j)) +
      antiSum n (fun i j => ((lenardScale (i+1) : ℝ)*(lenardScale (j+1) : ℝ))*
        (tauCorrelator ((i:ℤ)::(j:ℤ)::L) +
          labelledCoefficient L (MvPowerSeries.pderiv i topologicalTauPotential*
            MvPowerSeries.pderiv j topologicalTauPotential))) +
      (if n=0 ∧ L=[] then 1/4 else 0) := by
  have h := congrArg (labelledCoefficient L) (topologicalTauPotential_virasoro_equation n)
  simp only [labelledCoefficient_add, labelledCoefficient_two_mul, labelledCoefficient_smul,
    labelledCoefficient_partial_potential, labelledCoefficient_antiSum,
    labelledCoefficient_twoPartials, labelledCoefficient_C, Rat.cast_mul, Rat.cast_natCast] at h
  rw [labelledCoefficient_timesSum L hL] at h
  simp only [labelledCoefficient_smul, labelledCoefficient_partial_potential,
    Rat.cast_div, Rat.cast_natCast] at h
  by_cases hn : n=0 <;> by_cases hL0 : L=[] <;> simpa [hn, hL0] using h

end WP.Analysis.DifferentialPolynomials

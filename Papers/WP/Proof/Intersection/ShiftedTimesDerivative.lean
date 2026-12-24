import Papers.WP.Proof.Intersection.TauPotential

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

def shiftedEntry (f : ℕ → TimeSeries) (k : ℕ) : TimeSeries :=
  if k = 0 then 0 else f (k-1)

@[simp] theorem pderiv_shiftedEntry (f : ℕ → TimeSeries) (j k : ℕ) :
    MvPowerSeries.pderiv j (shiftedEntry f k) =
      shiftedEntry (fun i => MvPowerSeries.pderiv j (f i)) k := by
  by_cases hk : k = 0 <;> simp [shiftedEntry, hk]

theorem coeff_X_mul_of_not_support (f : TimeSeries) (d : ℕ →₀ ℕ) (k : ℕ)
    (hk : k ∉ d.support) : MvPowerSeries.coeff d (MvPowerSeries.X k*f) = 0 := by
  have hle : ¬Finsupp.single k 1 ≤ d := by
    rw [Finsupp.single_le_iff, Finsupp.notMem_support_iff.mp hk]
    omega
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, ite_eq_right hle]

theorem coeff_shiftedTimes_on_finset (f : ℕ → TimeSeries) (d : ℕ →₀ ℕ)
    (s : Finset ℕ) (hs : d.support ⊆ s) :
    MvPowerSeries.coeff d (shiftedTimes f) =
      ∑ k ∈ s, MvPowerSeries.coeff d (MvPowerSeries.X k*shiftedEntry f k) := by
  rw [coeff_shiftedTimes_as_products]
  apply Finset.sum_subset hs
  intro k hks hk
  exact coeff_X_mul_of_not_support _ d k hk

/-- The formal infinite time shift obeys the exact product rule for every partial. -/
theorem pderiv_shiftedTimes (f : ℕ → TimeSeries) (j : ℕ) :
    MvPowerSeries.pderiv j (shiftedTimes f) = shiftedEntry f j +
      shiftedTimes (fun i => MvPowerSeries.pderiv j (f i)) := by
  apply MvPowerSeries.ext
  intro d
  let q := d+Finsupp.single j 1
  let s := q.support
  have hd : d.support ⊆ s := by
    intro k hk
    simp only [Finsupp.mem_support_iff] at hk ⊢
    dsimp [s, q]
    by_cases hkj : k = j
    · subst k; simp
    · simpa [hkj] using hk
  have hj : j ∈ s := by simp [s, q, Finsupp.mem_support_iff]
  rw [MvPowerSeries.coeff_pderiv, coeff_shiftedTimes_on_finset f q s (by rfl)]
  calc
    (∑ k ∈ s, MvPowerSeries.coeff q (MvPowerSeries.X k*shiftedEntry f k)) *
        ((d j : ℚ)+1) =
        ∑ k ∈ s, MvPowerSeries.coeff d
          (MvPowerSeries.pderiv j (MvPowerSeries.X k*shiftedEntry f k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      exact (MvPowerSeries.coeff_pderiv _ d).symm
    _ = ∑ k ∈ s, ((if k = j then MvPowerSeries.coeff d (shiftedEntry f k) else 0) +
        MvPowerSeries.coeff d (MvPowerSeries.X k*
          shiftedEntry (fun i => MvPowerSeries.pderiv j (f i)) k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Derivation.leibniz, pderiv_shiftedEntry]
      by_cases hkj : k = j
      · subst k
        simp [smul_eq_mul, add_comm]
      · simp [smul_eq_mul, MvPowerSeries.pderiv_X_of_ne hkj, hkj]
    _ = MvPowerSeries.coeff d (shiftedEntry f j) +
        ∑ k ∈ s, MvPowerSeries.coeff d (MvPowerSeries.X k*
          shiftedEntry (fun i => MvPowerSeries.pderiv j (f i)) k) := by
      rw [Finset.sum_add_distrib]
      simp [hj]
    _ = MvPowerSeries.coeff d (shiftedEntry f j +
        shiftedTimes (fun i => MvPowerSeries.pderiv j (f i))) := by
      rw [map_add, coeff_shiftedTimes_on_finset _ d s hd]

end WP.Analysis.DifferentialPolynomials

import Papers.WP.Proof.Intersection.FullString

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The locally finite formal sum `Σᵢ tᵢ fᵢ`. -/
def timesSum (f : ℕ → TimeSeries) : TimeSeries := fun d =>
  ∑ k ∈ d.support, MvPowerSeries.coeff (d-Finsupp.single k 1) (f k)

@[simp] theorem coeff_timesSum (f : ℕ → TimeSeries) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (timesSum f) =
      ∑ k ∈ d.support, MvPowerSeries.coeff (d-Finsupp.single k 1) (f k) := rfl

@[simp] theorem coeff_zero_timesSum (f : ℕ → TimeSeries) :
    MvPowerSeries.coeff 0 (timesSum f) = 0 := by
  simp only [coeff_timesSum, Finsupp.support_zero, Finset.sum_empty]

theorem timesSum_shiftedEntry (f : ℕ → TimeSeries) :
    timesSum (shiftedEntry f) = shiftedTimes f := rfl

theorem coeff_timesSum_as_products (f : ℕ → TimeSeries) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (timesSum f) =
      ∑ k ∈ d.support, MvPowerSeries.coeff d (MvPowerSeries.X k*f k) := by
  rw [coeff_timesSum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : Finsupp.single k 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, ite_eq_left hk', one_mul]

theorem coeff_timesSum_on_finset (f : ℕ → TimeSeries) (d : ℕ →₀ ℕ)
    (s : Finset ℕ) (hs : d.support ⊆ s) :
    MvPowerSeries.coeff d (timesSum f) =
      ∑ k ∈ s, MvPowerSeries.coeff d (MvPowerSeries.X k*f k) := by
  rw [coeff_timesSum_as_products]
  apply Finset.sum_subset hs
  intro k hks hk
  exact coeff_X_mul_of_not_support _ d k hk

theorem pderiv_timesSum (f : ℕ → TimeSeries) (j : ℕ) :
    MvPowerSeries.pderiv j (timesSum f) = f j +
      timesSum (fun i => MvPowerSeries.pderiv j (f i)) := by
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
  rw [MvPowerSeries.coeff_pderiv, coeff_timesSum_on_finset f q s (by rfl)]
  calc
    (∑ k ∈ s, MvPowerSeries.coeff q (MvPowerSeries.X k*f k)) * ((d j : ℚ)+1) =
        ∑ k ∈ s, MvPowerSeries.coeff d
          (MvPowerSeries.pderiv j (MvPowerSeries.X k*f k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      exact (MvPowerSeries.coeff_pderiv _ d).symm
    _ = ∑ k ∈ s, ((if k = j then MvPowerSeries.coeff d (f k) else 0) +
        MvPowerSeries.coeff d (MvPowerSeries.X k*MvPowerSeries.pderiv j (f k))) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Derivation.leibniz]
      by_cases hkj : k = j
      · subst k
        simp [smul_eq_mul, add_comm]
      · simp [smul_eq_mul, MvPowerSeries.pderiv_X_of_ne hkj, hkj]
    _ = MvPowerSeries.coeff d (f j) +
        ∑ k ∈ s, MvPowerSeries.coeff d (MvPowerSeries.X k*MvPowerSeries.pderiv j (f k)) := by
      rw [Finset.sum_add_distrib]
      simp [hj]
    _ = MvPowerSeries.coeff d (f j + timesSum (fun i => MvPowerSeries.pderiv j (f i))) := by
      rw [map_add, coeff_timesSum_on_finset _ d s hd]

theorem timesSum_add (f g : ℕ → TimeSeries) :
    timesSum (fun i => f i+g i) = timesSum f + timesSum g := by
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_timesSum, map_add, Finset.sum_add_distrib]

theorem timesSum_sub (f g : ℕ → TimeSeries) :
    timesSum (fun i => f i-g i) = timesSum f - timesSum g := by
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_timesSum, map_sub, Finset.sum_sub_distrib]

theorem timesSum_smul (a : ℚ) (f : ℕ → TimeSeries) :
    timesSum (fun i => a • f i) = a • timesSum f := by
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_timesSum, MvPowerSeries.coeff_smul, Finset.mul_sum]

theorem timesSum_mul (f : ℕ → TimeSeries) (g : TimeSeries) :
    timesSum (fun i => f i*g) = timesSum f*g := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_timesSum_as_products, MvPowerSeries.coeff_mul]
  calc
    (∑ k ∈ d.support, MvPowerSeries.coeff d (MvPowerSeries.X k*(f k*g))) =
        ∑ k ∈ d.support, ∑ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 (MvPowerSeries.X k*f k)*MvPowerSeries.coeff p.2 g := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, MvPowerSeries.coeff_mul]
    _ = ∑ p ∈ Finset.antidiagonal d, (∑ k ∈ d.support,
          MvPowerSeries.coeff p.1 (MvPowerSeries.X k*f k))*MvPowerSeries.coeff p.2 g := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpd : p.1 ≤ d := by
        have he := Finset.mem_antidiagonal.mp hp
        rw [← he]
        exact le_self_add
      rw [coeff_timesSum_on_finset f p.1 d.support (Finsupp.support_mono hpd)]

theorem timesSum_mul_left (g : TimeSeries) (f : ℕ → TimeSeries) :
    timesSum (fun i => g*f i) = g*timesSum f := by
  simpa only [mul_comm g] using timesSum_mul f g

end WP.Analysis.DifferentialPolynomials

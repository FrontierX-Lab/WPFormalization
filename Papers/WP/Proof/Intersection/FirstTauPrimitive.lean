import Papers.WP.Proof.Intersection.StringEquation

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

private def nonzeroIndex (d : ℕ →₀ ℕ) (hd : d ≠ 0) : ℕ :=
  Classical.choose (Finsupp.ne_iff.mp hd)

private theorem nonzeroIndex_spec (d : ℕ →₀ ℕ) (hd : d ≠ 0) :
    d (nonzeroIndex d hd) ≠ 0 := Classical.choose_spec (Finsupp.ne_iff.mp hd)

/-- An actual formal primitive, normalized to have constant coefficient zero. -/
def formalPrimitive (B : ℕ → TimeSeries) : TimeSeries := fun d =>
  if hd : d = 0 then 0 else
    MvPowerSeries.coeff (d-Finsupp.single (nonzeroIndex d hd) 1)
      (B (nonzeroIndex d hd)) / (d (nonzeroIndex d hd) : ℚ)

@[simp] theorem coeff_zero_formalPrimitive (B : ℕ → TimeSeries) :
    MvPowerSeries.coeff 0 (formalPrimitive B) = 0 := by simp [formalPrimitive, MvPowerSeries.coeff_apply]

private theorem coeff_formalPrimitive_nonzero (B : ℕ → TimeSeries)
    (d : ℕ →₀ ℕ) (hd : d ≠ 0) :
    MvPowerSeries.coeff d (formalPrimitive B) =
      MvPowerSeries.coeff (d-Finsupp.single (nonzeroIndex d hd) 1)
        (B (nonzeroIndex d hd)) / (d (nonzeroIndex d hd) : ℚ) := by
  simp [formalPrimitive, MvPowerSeries.coeff_apply, hd]

/-- Formal Poincare lemma for a countable closed one-form over the rationals. -/
theorem pderiv_formalPrimitive (B : ℕ → TimeSeries)
    (hB : ∀ i k, MvPowerSeries.pderiv i (B k) = MvPowerSeries.pderiv k (B i))
    (k : ℕ) : MvPowerSeries.pderiv k (formalPrimitive B) = B k := by
  apply MvPowerSeries.ext
  intro d
  let q := d+Finsupp.single k 1
  have hq : q ≠ 0 := by
    intro h
    have hh := congrArg (fun e : ℕ →₀ ℕ => e k) h
    simp [q] at hh
  let i := nonzeroIndex q hq
  have hi : q i ≠ 0 := nonzeroIndex_spec q hq
  have hiQ : (q i : ℚ) ≠ 0 := by exact_mod_cast hi
  have hqk : q k = d k+1 := by simp [q]
  have hqsub : q-Finsupp.single k 1 = d := by simp [q]
  rw [MvPowerSeries.coeff_pderiv, coeff_formalPrimitive_nonzero B q hq]
  change MvPowerSeries.coeff (q-Finsupp.single i 1) (B i) / (q i : ℚ) *
    ((d k : ℚ)+1) = MvPowerSeries.coeff d (B k)
  by_cases hik : i = k
  · rw [hik, hqsub, hqk]
    have hkQ : (d k : ℚ)+1 ≠ 0 := by positivity
    push_cast
    field_simp
  · let r := q-Finsupp.single i 1-Finsupp.single k 1
    have hri : r+Finsupp.single i 1 = d := by
      ext j
      have hi' := Nat.one_le_iff_ne_zero.mpr hi
      dsimp [r]
      by_cases hji : j = i
      · subst j
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik]
        have hqi : q i = d i := by simp [q, hik]
        omega
      · by_cases hjk : j = k
        · subst j
          simp [Finsupp.single_eq_of_ne hji, hqk]
        · simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hjk, q]
    have hrk : r+Finsupp.single k 1 = q-Finsupp.single i 1 := by
      apply tsub_add_cancel_of_le
      apply Finsupp.single_le_iff.mpr
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (Ne.symm hik)]
      omega
    have hriN : r i+1 = q i := by
      have hh := congrArg (fun e : ℕ →₀ ℕ => e i) hri
      have hqi : q i = d i := by simp [q, hik]
      simpa [hqi] using hh
    have hrkN : r k+1 = q k := by
      have hh := congrArg (fun e : ℕ →₀ ℕ => e k) hrk
      simpa [Ne.symm hik] using hh
    have hriQ : (r i : ℚ)+1 = (q i : ℚ) := by exact_mod_cast hriN
    have hrkQ : (r k : ℚ)+1 = (d k : ℚ)+1 := by exact_mod_cast (hrkN.trans hqk)
    have h := congrArg (MvPowerSeries.coeff r) (hB i k)
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hri, hrk,
      hriQ, hrkQ] at h
    field_simp
    linear_combination -h

theorem formalPrimitive_unique (B : ℕ → TimeSeries)
    (hB : ∀ i k, MvPowerSeries.pderiv i (B k) = MvPowerSeries.pderiv k (B i))
    (v : TimeSeries) (hv : ∀ k, MvPowerSeries.pderiv k v = B k)
    (h0 : MvPowerSeries.coeff 0 v = 0) : v = formalPrimitive B := by
  apply MvPowerSeries.pderiv.ext
  · intro k
    rw [hv, pderiv_formalPrimitive B hB]
  · simpa only [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_formalPrimitive] using h0

/-- The normalized first spatial derivative of the prospective tau potential. -/
def spatialTauDerivative : TimeSeries := formalPrimitive firstTauRow

theorem pderiv_spatialTauDerivative (k : ℕ) :
    MvPowerSeries.pderiv k spatialTauDerivative = firstTauRow k :=
  pderiv_formalPrimitive firstTauRow firstTauRow_closed k

theorem pderiv_zero_spatialTauDerivative :
    MvPowerSeries.pderiv 0 spatialTauDerivative = topologicalKdVSolution := by
  rw [pderiv_spatialTauDerivative, firstTauRow_zero]

@[simp] theorem coeff_zero_spatialTauDerivative :
    MvPowerSeries.coeff 0 spatialTauDerivative = 0 := coeff_zero_formalPrimitive _

end WP.Analysis.DifferentialPolynomials

import Papers.WP.Proof.Intersection.IteratedFlows

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

abbrev TimeSeries := MvPowerSeries ℕ ℚ

/-- The actual multi-time formal evolution, with arbitrary rational initial jet. -/
def formalEvolution (initial : ℕ → ℚ) (p : Jet) : TimeSeries :=
  fun d => MvPolynomial.eval initial (iteratedFlows d p) / (multiFactorial d : ℚ)

@[simp] theorem coeff_formalEvolution (initial : ℕ → ℚ) (p : Jet) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (formalEvolution initial p) =
      MvPolynomial.eval initial (iteratedFlows d p) / (multiFactorial d : ℚ) := rfl

@[simp] theorem coeff_zero_formalEvolution (initial : ℕ → ℚ) (p : Jet) :
    MvPowerSeries.coeff 0 (formalEvolution initial p) = MvPolynomial.eval initial p := by
  simp

theorem formalEvolution_add (initial : ℕ → ℚ) (p q : Jet) :
    formalEvolution initial (p+q) = formalEvolution initial p + formalEvolution initial q := by
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_formalEvolution, map_add, iteratedFlows_add, add_div]

theorem formalEvolution_smul (initial : ℕ → ℚ) (a : ℚ) (p : Jet) :
    formalEvolution initial (a • p) = a • formalEvolution initial p := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_formalEvolution, iteratedFlows_smul, MvPowerSeries.coeff_smul,
    coeff_formalEvolution]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
  ring

@[simp] theorem formalEvolution_zero (initial : ℕ → ℚ) : formalEvolution initial 0 = 0 := by
  have h := formalEvolution_smul initial 0 0
  simpa using h

/-- Every formal time derivative is exactly the corresponding polynomial evolution. -/
theorem pderiv_formalEvolution (initial : ℕ → ℚ) (p : Jet) (k : ℕ) :
    MvPowerSeries.pderiv k (formalEvolution initial p) =
      formalEvolution initial (kdvEvolution k p) := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_pderiv]
  simp only [coeff_formalEvolution, multiFactorial_add_single, iteratedFlows_add_single,
    iteratedFlows_commute, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (multiFactorial d : ℚ) ≠ 0 := by exact_mod_cast multiFactorial_ne_zero d
  have h2 : (d k : ℚ)+1 ≠ 0 := by positivity
  field_simp

/-- Incrementing one coordinate at a time exhausts all natural multi-indices. -/
theorem multiIndex_induction {P : (ℕ →₀ ℕ) → Prop} (h0 : P 0)
    (hs : ∀ d k, P d → P (d+Finsupp.single k 1)) (d : ℕ →₀ ℕ) : P d := by
  have hL (L : Multiset ℕ) : P L.toFinsupp := by
    induction L using Multiset.induction_on with
    | empty => simpa using h0
    | cons k L ih =>
      have h := hs L.toFinsupp k ih
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      simpa only [add_comm] using h
  simpa using hL d.toMultiset

end WP.Analysis.DifferentialPolynomials

import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.VirasoroCoefficients
import Papers.WP.Proof.Intersection.KdV.LabelledProduct

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

def correlatorMerger (n : ℕ) (L : List ℤ) : ℝ :=
  ∑ j ∈ Finset.range L.length,
    ((lenardScale (L[j]!.toNat+n+1) : ℝ)/(lenardScale L[j]!.toNat : ℝ))*
      tauCorrelator (((L[j]!.toNat+n:ℕ):ℤ)::L.eraseIdx j)

def correlatorHandle (n : ℕ) (L : List ℤ) : ℝ :=
  antiSum n (fun i j => ((lenardScale (i+1) : ℝ)*(lenardScale (j+1) : ℝ))*
    tauCorrelator ((i:ℤ)::(j:ℤ)::L))

def correlatorSeparating (n : ℕ) (L : List ℤ) : ℝ :=
  antiSum n (fun i j => ((lenardScale (i+1) : ℝ)*(lenardScale (j+1) : ℝ))*
    WP.descendantConvolution (fun I => tauCorrelator ((i:ℤ)::I))
      (fun I => tauCorrelator ((j:ℤ)::I)) L)

/-- Exact ordered labelled splitting, with repeated and negative labels preserved. -/
theorem labelledCoefficient_product_partials (L : List ℤ) (i j : ℕ) :
    labelledCoefficient L (MvPowerSeries.pderiv i topologicalTauPotential*
      MvPowerSeries.pderiv j topologicalTauPotential) =
      WP.descendantConvolution (fun I => tauCorrelator ((i:ℤ)::I))
        (fun I => tauCorrelator ((j:ℤ)::I)) L := by
  rw [labelledCoefficient_mul]
  simp only [labelledCoefficient_partial_potential]

/-- The actual tau coefficients satisfy the complete labelled DVV recursion
before selecting a genus. The constants, merger factors and ordered splitting
all come from the proved all-index Virasoro equation. -/
theorem tauCorrelator_dvv (n : ℕ) (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k) :
    (lenardScale (n+2) : ℝ)*tauCorrelator (((n+1:ℕ):ℤ)::L) =
      correlatorMerger n L + (1/2 : ℝ)*correlatorHandle n L +
      (1/2 : ℝ)*correlatorSeparating n L +
      (if n=0 ∧ L=[] then 1/8 else 0) := by
  have h := tauCorrelator_virasoro_raw n L hL
  simp only [labelledCoefficient_product_partials, mul_add, antiSum_add] at h
  unfold correlatorMerger correlatorHandle correlatorSeparating
  split_ifs at h ⊢ <;> linear_combination h/2

end WP.Analysis.DifferentialPolynomials

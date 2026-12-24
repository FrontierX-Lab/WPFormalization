import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.NativeSeriesEquation

/-! Published BC (18) assigns the nil cell unit mass even at pi. The native
admissibility convention excludes pi for EVERY shape. This explicit one-
coefficient formal extension is not a change to a native measure or law. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open scoped ENNReal

lemma native_endpoint_cell_zero (s:Shape) : cellMeasure Real.pi s=0 := by
  unfold cellMeasure
  have hs:{x:Coordinates s | Admissible Real.pi s x}=∅:=by
    ext x
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    intro hx
    cases s with
    | nil => exact (lt_irrefl _) hx.2
    | node u l r => cases u;exact (lt_irrefl _) hx.2.1
  rw [hs,Measure.restrict_empty]

lemma native_endpoint_coefficient_zero (N:ℕ) : treeCoefficient N Real.pi=0 := by
  simp [treeCoefficient,native_endpoint_cell_zero]

lemma native_endpoint_critical_measure_zero : criticalTreeMeasure Real.pi=0 := by
  simp [criticalTreeMeasure,native_endpoint_cell_zero]

def publishedCoefficient (N:ℕ) (θ:ℝ) : ℝ≥0∞ :=
  if N=1 ∧ θ=Real.pi then 1 else treeCoefficient N θ

lemma publishedCoefficient_eq_native (N:ℕ) (θ:ℝ) (hθ:θ<Real.pi) :
    publishedCoefficient N θ=treeCoefficient N θ := by
  exact ite_eq_right (by rintro ⟨_,h⟩;subst θ;exact (lt_irrefl _) hθ)

lemma publishedCoefficient_eq_native_of_two_le (N:ℕ) (hN:2 ≤ N) (θ:ℝ) :
    publishedCoefficient N θ=treeCoefficient N θ := by
  exact ite_eq_right (by rintro ⟨h,_⟩;omega)

lemma publishedCoefficient_endpoint (N:ℕ) :
    publishedCoefficient N Real.pi=if N=1 then 1 else 0 := by
  simp only [publishedCoefficient,and_true,native_endpoint_coefficient_zero]

def publishedFormalSeries (x θ:ℝ) : ℝ≥0∞ :=
  ∑' N:ℕ,ENNReal.ofReal x^N*publishedCoefficient N θ

lemma publishedFormalSeries_endpoint (x:ℝ) : publishedFormalSeries x Real.pi=ENNReal.ofReal x := by
  classical
  unfold publishedFormalSeries
  simp only [publishedCoefficient_endpoint,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single 1]
  · simp only [↓reduceIte,pow_one]
  · intro N hN
    exact ite_eq_right hN

lemma publishedFormalSeries_eq_native (x θ:ℝ) (hθ:θ<Real.pi) :
    publishedFormalSeries x θ=treeSeries x θ := by
  unfold publishedFormalSeries treeSeries
  simp only [publishedCoefficient_eq_native _ θ hθ]

end WP.V5.Brownian.BC.CoefficientRoot

import Papers.WP.Proof.Analysis.FormalAnalyticBridge
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Identification of the constant and linear terms of the actual analytic
realization of the multivariate formal coefficients. -/

noncomputable section
namespace WP.Analysis
open WP.Majorant
open scoped BigOperators NNReal ENNReal
set_option maxHeartbeats 1200000

@[simp]
theorem degreeIndices_zero (m : ℕ) : degreeIndices m 0 = {0} := by
  simp [degreeIndices]

theorem degreeIndices_one (m : ℕ) :
    degreeIndices m 1 = Finset.univ.image
      (fun s : Option (Fin m) => Finsupp.single s 1) := by
  classical
  ext α
  simp only [mem_degreeIndices, Finset.mem_image, Finset.mem_univ, true_and]
  simpa only [multiDegree, eq_comm] using Finsupp.sum_eq_one_iff α

/-- Degree zero of the analytic realization is the original constant term. -/
theorem formalMultilinearOfMv_zero {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ)
    (v : Fin 0 → Option (Fin m) → ℝ) :
    formalMultilinearOfMv Φ 0 v = MvPowerSeries.coeff 0 Φ := by
  have hv : v = fun _ => 0 := funext fun i => Fin.elim0 i
  rw [hv, formalMultilinearOfMv_diagonal]
  simp

/-- Degree one is precisely the original coefficient linear form. -/
theorem formalMultilinearOfMv_one_diagonal {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (x : Option (Fin m) → ℝ) :
    formalMultilinearOfMv Φ 1 (fun _ => x) =
      ∑ s, MvPowerSeries.coeff (Finsupp.single s 1) Φ * x s := by
  classical
  rw [formalMultilinearOfMv_diagonal, degreeIndices_one, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro s hs
    congr 1
    simp [Finsupp.single_apply]
  · intro s hs t ht hst
    exact (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hst

/-- The continuous linear derivative determined by the formal degree-one terms. -/
def mvCoefficientLinearMap {m : ℕ} (Φ : MvPowerSeries (Option (Fin m)) ℝ) :
    (Option (Fin m) → ℝ) →L[ℝ] ℝ :=
  ∑ s, MvPowerSeries.coeff (Finsupp.single s 1) Φ • ContinuousLinearMap.proj s

@[simp]
theorem mvCoefficientLinearMap_apply {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (x : Option (Fin m) → ℝ) :
    mvCoefficientLinearMap Φ x =
      ∑ s, MvPowerSeries.coeff (Finsupp.single s 1) Φ * x s := by
  simp [mvCoefficientLinearMap]

theorem formalMultilinearOfMv_curry_one {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) :
    continuousMultilinearCurryFin1 ℝ (Option (Fin m) → ℝ) ℝ
      (formalMultilinearOfMv Φ 1) = mvCoefficientLinearMap Φ := by
  ext x
  rw [continuousMultilinearCurryFin1_apply]
  have hx : Fin.snoc 0 x = (fun _ : Fin 1 => x) := by
    funext i
    fin_cases i
    rfl
  rw [hx, formalMultilinearOfMv_one_diagonal, mvCoefficientLinearMap_apply]

/-- The actual analytic sum has the original formal constant term. -/
theorem formalMultilinearOfMv_sum_zero {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 < r)
    (hconv : Summable (fun α => |MvPowerSeries.coeff α Φ| * r ^ multiDegree α)) :
    (formalMultilinearOfMv Φ).sum 0 = MvPowerSeries.coeff 0 Φ := by
  have h := (formalMultilinearOfMv_hasFPowerSeriesAt Φ r hr hconv).coeff_zero (fun _ => 0)
  rw [formalMultilinearOfMv_zero] at h
  exact h.symm

/-- The analytic sum's derivative is exactly the original coefficient Jacobian,
so the original determinant hypothesis can be used without a changed matrix. -/
theorem formalMultilinearOfMv_hasStrictFDerivAt {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 < r)
    (hconv : Summable (fun α => |MvPowerSeries.coeff α Φ| * r ^ multiDegree α)) :
    HasStrictFDerivAt (formalMultilinearOfMv Φ).sum (mvCoefficientLinearMap Φ) 0 := by
  simpa only [formalMultilinearOfMv_curry_one] using
    (formalMultilinearOfMv_hasFPowerSeriesAt Φ r hr hconv).hasStrictFDerivAt

end WP.Analysis

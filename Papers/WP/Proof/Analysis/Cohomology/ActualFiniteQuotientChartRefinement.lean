import Papers.WP.Proof.Analysis.Cohomology.ActualOrientedChartTopIntegral

/-! Integration is unchanged when an actual finite quotient chart is
refined by oriented disjoint sheets with the corresponding index. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Function
open scoped BigOperators

namespace WP.Geometry.Cohomology

/-- Change of charts for finite disjoint refinements. The upper stabilizer order
is the lower order times the number of actual disjoint lifts, and the full group
orders are retained in both integrals. -/
theorem finiteQuotientTopIntegral_refinement {G H I : Type} [Fintype G] [Fintype H] [Fintype I]
    [Nonempty G] [Nonempty H] {d : ℕ} (U : Set (Fin d → ℝ)) (hU : MeasurableSet U)
    (f : I → (Fin d → ℝ) → (Fin d → ℝ))
    (D : I → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInj : ∀ i, InjOn (f i) U) (hD : ∀ i x, x ∈ U → HasFDerivWithinAt (f i) (D i x) U x)
    (hOrient : ∀ i x, x ∈ U → 0 ≤ (D i x).det)
    (hMeas : ∀ i, MeasurableSet (f i '' U)) (hSep : Pairwise (Disjoint on fun i => f i '' U))
    (hIndex : Fintype.card G = Fintype.card I * Fintype.card H)
    (α β : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ)
    (hβ : ∀ i x, x ∈ U → (α (f i x)).compContinuousLinearMap (D i x) = β x)
    (hInt : Integrable (fun x => α x (Pi.basisFun ℝ (Fin d)))) :
    finiteQuotientTopIntegral G (⋃ i, f i '' U) α = finiteQuotientTopIntegral H U β := by
  have hSheet (i : I) : realChartTopIntegral (f i '' U) α = realChartTopIntegral U β := by
    rw [← realChartTopIntegral_pullback U hU (f i) (D i) (hInj i) (hD i) (hOrient i)]
    apply setIntegral_congr_fun hU
    intro x hx
    change ((α (f i x)).compContinuousLinearMap (D i x)) (Pi.basisFun ℝ (Fin d)) =
      β x (Pi.basisFun ℝ (Fin d))
    rw [hβ i x hx]
  have hSheets : realChartTopIntegral (⋃ i, f i '' U) α =
      (Fintype.card I : ℝ) * realChartTopIntegral U β := by
    calc
      realChartTopIntegral (⋃ i, f i '' U) α = ∑ i, realChartTopIntegral (f i '' U) α :=
        integral_iUnion_fintype hMeas hSep (fun _ => hInt.integrableOn)
      _ = _ := by simp only [hSheet, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hi : Fintype.card I ≠ 0 := by
    intro h
    exact Fintype.card_ne_zero (α := G) (by simpa only [h, zero_mul] using hIndex)
  have hiR : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hi
  have hIndexR : (Fintype.card G : ℝ) = (Fintype.card I : ℝ) * (Fintype.card H : ℝ) := by
    exact_mod_cast hIndex
  unfold finiteQuotientTopIntegral
  rw [hSheets, hIndexR, mul_inv_rev]
  calc
    (Fintype.card H : ℝ)⁻¹ * (Fintype.card I : ℝ)⁻¹ *
        ((Fintype.card I : ℝ) * realChartTopIntegral U β) =
      (Fintype.card H : ℝ)⁻¹ *
        (((Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ)) * realChartTopIntegral U β) := by
          ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hiR, one_mul]

end WP.Geometry.Cohomology

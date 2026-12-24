import Papers.WP.Proof.Analysis.Cohomology.ActualCompactModelTopStokes
import Papers.WP.Proof.Analysis.Cohomology.ActualOrientedChartTopIntegral

/-! Stokes on an actual chart domain for forms supported inside it, with the
finite stabilizer normalization used by the local quotient integral. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory ContinuousAlternatingMap Set Function

namespace WP.Geometry.Cohomology

/-- A derivative of a compactly supported form integrates to zero inside any
chart domain containing its support, for the actual finite quotient measure. -/
theorem finiteQuotientTopIntegral_extDeriv_eq_zero (G : Type) [Fintype G] {n : ℕ}
    (U : Set (Fin (n + 1) → ℝ))
    (α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hα : ContDiff ℝ 1 α) (hs : HasCompactSupport α) (hU : tsupport α ⊆ U) :
    finiteQuotientTopIntegral G U (extDeriv α) = 0 := by
  have hZero (x : Fin (n + 1) → ℝ) (hx : x ∉ U) : extDeriv α x = 0 := by
    have hOutside : x ∉ tsupport α := fun h => hx (hU h)
    simp only [extDeriv, fderiv_of_notMem_tsupport ℝ hOutside,
      ← alternatizeUncurryFinCLM_apply, _root_.map_zero]
  have hWhole :
      realChartTopIntegral U (extDeriv α) = realModelTopIntegral (n + 1) (extDeriv α) := by
    unfold realChartTopIntegral realModelTopIntegral
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp only [hZero x hx, ContinuousAlternatingMap.coe_zero, Pi.zero_apply])]
    have hBasis : (Pi.basisFun ℝ (Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) → ℝ) =
        fun i => Pi.single i 1 := funext fun i => Pi.basisFun_apply ℝ (Fin (n + 1)) i
    rw [hBasis]
  rw [finiteQuotientTopIntegral, hWhole, realModelTopIntegral_extDeriv_eq_zero α hα hs, mul_zero]

end WP.Geometry.Cohomology

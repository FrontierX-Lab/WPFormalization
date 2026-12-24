import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRealStableParameter

/-! The original zero-parameter-sum quantifier shape, with the parameter
proved from the positive-real amplitude and H0 literally the actual slit Borel H.
Identification with the selected anti-Stokes parameter remains a separate task. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveBorel

/-- The original angular and real-radius quantifiers, for the genuine real
stable parameter and the original actual Borel-Laplace functions. -/
theorem actualRealStableParameter_zero_sum (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    (hzero : actualRealStableParameter s h = 0) :
    ∀ φ : ℝ, 0 < φ → φ < Real.pi / 2 →
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, ξ₀ ≤ ξ →
        h (ξ : ℂ) = laplaceAlong slitBorelH (-sideSign s * φ) ξ := by
  obtain ⟨R,hR,he⟩ := actualRealStableParameter_zero_tail s h hn hzero
  intro φ hφ hφpi
  obtain ⟨S,_hS,hs⟩ := actualNativeSolution_original_ray s φ hφ hφpi
  refine ⟨max R S,lt_max_of_lt_left hR,?_⟩
  intro ξ hξ
  exact (he ξ ((le_max_left _ _).trans hξ)).trans (hs ξ ((le_max_right _ _).trans hξ))

end WP.Analysis.PainleveNativeStable

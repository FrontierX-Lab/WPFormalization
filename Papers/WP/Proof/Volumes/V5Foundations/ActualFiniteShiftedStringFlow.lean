import Papers.WP.Proof.Volumes.StringFlowProof
/-! The complete original finite shifted string-flow statement, including
all stable genus/marking combinations and the two-sided origin derivative. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsStringProof
open Set

theorem finite_shifted_string_flow_proved (P : PsiTheory) (g n : ℕ) (hs : Stable g n) :
    AnalyticOnNhd ℝ (fun Y => shifted P g (List.replicate n 0) Y) (Ico (0:ℝ) y₀) ∧
    shifted P g (List.replicate n 0) 0 = markedF P g n 0 ∧
    (∀ Y ∈ Ico (0:ℝ) y₀,
      HasDerivAt (fun t => shifted P g (List.replicate n 0) t)
        (a Y*shifted P g (List.replicate (n+1) 0) Y) Y ∧
      shifted P g (List.replicate n 0) Y = markedF P g n (XR Y)) := by
  refine ⟨?_,?_,?_⟩
  · intro Y hY
    exact shifted_zero_analyticAt P g n hs Y (a_pos Y hY).ne'
  · simpa only [XR_zero] using string_flow_proof P g n hs 0 ⟨le_rfl,y₀_pos⟩
  · intro Y hY
    exact ⟨shifted_zero_hasDerivAt P g n hs Y (a_pos Y hY).ne',string_flow_proof P g n hs Y hY⟩

end WP.V5.FoundationsStringProof
